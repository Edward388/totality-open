/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 395. found/Owf395 -- the test on 6-tuples that rebuilds a generator sample, and the
  all-real hybrid as a count of the test on generator outputs
  (T332, Liu--Pass forward for general one-way functions, C2e (b5) 1).

  For a bit test Tg on pairs and the passed advice W = <gW, 1^dd, Wt>, the 6-tuple test
      Tb <fx, s2, z, h, v, W> = Tg <((h ++ z) ++ (gW ++ s2)) ++ (v ++ rT dd fx s2), Wt>
  is computed when Tg is.  When gW is a guess word with valB gW = K <= n + 1, dd = n + 1 - K and
  |s2| >= (n+1) |f x|, the sample is exactly the generator output Gf f (x ++ ((h ++ z) ++ (gW ++
  s2))) with v = rT K x h, so the all-real hybrid hh G (Owf387) counts Tg on generator outputs:
    * smp, Tb, cf_Tb, Tb_val;
    * padTo_long: padTo m l = l when m <= |l|; gf_smp;
    * sub_self', hh_G.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf394

namespace Found.Owf395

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
open Found.Owf379 (Gf Gf_at)
open Found.Owf387 (hh)
open Found.Owf391 (q6 t3)
open Found.Owf393 (IsQ6)

def smp (q : List Bool) : List Bool :=
  ((pk 3 q ++ pk 2 q) ++ (pk 0 (pk 5 q) ++ pk 1 q)) ++ (pk 4 q ++ rT (pk 1 (pk 5 q)).length (pk 0 q) (pk 1 q))

def Tb (Tg : List Bool -> Bool) (q : List Bool) : Bool := Tg (enc (smp q) (enc (pk 2 (pk 5 q)) []))

theorem w0 (A B C : List Bool) : pk 0 (t3 A B C) = A := pk0 _ _
theorem w1 (A B C : List Bool) : pk 1 (t3 A B C) = B := by unfold t3; rw [pkS, pk0]
theorem w2 (A B C : List Bool) : pk 2 (t3 A B C) = C := by unfold t3; rw [pkS, pkS, pk0]

section
variable (A B C D E F : List Bool)
theorem s0 : pk 0 (q6 A B C D E F) = A := pk0 _ _
theorem s1 : pk 1 (q6 A B C D E F) = B := by unfold q6; rw [pkS, pk0]
theorem s2' : pk 2 (q6 A B C D E F) = C := by unfold q6; rw [pkS, pkS, pk0]
theorem s3 : pk 3 (q6 A B C D E F) = D := by unfold q6; rw [pkS, pkS, pkS, pk0]
theorem s4 : pk 4 (q6 A B C D E F) = E := by unfold q6; rw [pkS, pkS, pkS, pkS, pk0]
theorem s5 : pk 5 (q6 A B C D E F) = F := by unfold q6; rw [pkS, pkS, pkS, pkS, pkS, pk0]
end

theorem cf_pkQ (k d : Nat) (hkd : (k + 1) + d = 6) : CompF IsQ6 (pk k) :=
  cf_mono (IsTupF (k + 1)) IsQ6 (pk k) (cf_proj k) (fun z h => by
    have ⟨A, B, C, D, E, F, hz, _⟩ := h
    have h6 : IsTupF 6 (q6 A B C D E F) :=
      Found.Owf276.tup_enc 5 _ _ (Found.Owf276.tup_enc 4 _ _ (Found.Owf276.tup_enc 3 _ _
        (Found.Owf276.tup_enc 2 _ _ (Found.Owf276.tup_enc 1 _ _ (Found.Owf276.tup_enc 0 _ _ True.intro)))))
    rw [<- hz, <- hkd] at h6
    exact Found.Owf227.tup_down d (k + 1) z h6)

theorem cf_pkW (k d : Nat) (hkd : (k + 1) + d = 3) : CompF IsQ6 (fun q => pk k (pk 5 q)) :=
  cf_comp IsQ6 (IsTupF (k + 1)) (pk 5) (pk k) (cf_pkQ 5 0 rfl) (cf_proj k) (fun z h => by
    have ⟨A, B, C, D, E, F, hz, hF⟩ := h
    rw [hz, s5]
    rw [<- hkd] at hF
    exact Found.Owf227.tup_down d (k + 1) F hF)

theorem cf_Tb (Tg : List Bool -> Bool) (hTg : CompF Found.Owf222.IsP (fun y => tr (bitv (Tg y)))) :
    CompF IsQ6 (fun q => tr (bitv (Tb Tg q))) := by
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
  have cR : CompF IsQ6 (fun q => rT (pk 1 (pk 5 q)).length (pk 0 q) (pk 1 q)) := by
    have cIn : CompF IsQ6 (fun q => t3 (tr (pk 1 (pk 5 q)).length) (pk 0 q) (pk 1 q)) :=
      cf_cons2 IsQ6 _ _ cL (cf_cons2 IsQ6 _ _ c0 (cf_cons2 IsQ6 _ _ c1 (Found.Owf222.cf_nil IsQ6)))
    have c := cf_comp IsQ6 Found.Owf224.IsRT _ _ cIn Found.Owf224.cf_rT (fun _ _ =>
      Exists.intro _ (Exists.intro _ (Exists.intro _ rfl)))
    exact cf_ext IsQ6 _ _ c (fun q _ => by
      show rT (pk 1 (pk 5 q)).length (pk 0 q) (pk 1 q) =
        rT (Found.Owf219.fE (t3 (tr (pk 1 (pk 5 q)).length) (pk 0 q) (pk 1 q))).length
          (Found.Owf219.fE (Found.Owf219.sE (t3 (tr (pk 1 (pk 5 q)).length) (pk 0 q) (pk 1 q))))
          (Found.Owf219.fE (Found.Owf219.sE (Found.Owf219.sE (t3 (tr (pk 1 (pk 5 q)).length) (pk 0 q) (pk 1 q)))))
      unfold t3
      rw [Found.Owf219.sE_enc, Found.Owf219.sE_enc, Found.Owf219.fE_enc, Found.Owf219.fE_enc,
        Found.Owf219.fE_enc, tr_len])
  have cS : CompF IsQ6 smp :=
    cf_app2 IsQ6 _ _ (cf_app2 IsQ6 _ _ (cf_app2 IsQ6 _ _ c3 c2) (cf_app2 IsQ6 _ _ d0 c1)) (cf_app2 IsQ6 _ _ c4 cR)
  have cP : CompF IsQ6 (fun q => enc (smp q) (enc (pk 2 (pk 5 q)) [])) :=
    cf_cons2 IsQ6 _ _ cS (cf_cons2 IsQ6 _ _ d2 (Found.Owf222.cf_nil IsQ6))
  exact cf_comp IsQ6 Found.Owf222.IsP _ _ cP hTg (fun _ _ => Exists.intro _ (Exists.intro _ rfl))

theorem Tb_val (Tg : List Bool -> Bool) (fx s2 z h v gW Wt : List Bool) (dd : Nat) :
    Tb Tg (q6 fx s2 z h v (t3 gW (tr dd) Wt)) =
      Tg (enc (((h ++ z) ++ (gW ++ s2)) ++ (v ++ rT dd fx s2)) (enc Wt [])) := by
  unfold Tb smp
  rw [s0, s1, s2', s3, s4, s5, w0, w1, w2, tr_len]

theorem padTo_long : forall (m : Nat) (l : List Bool), m <= l.length -> padTo m l = l
  | 0, [], _ => rfl
  | 0, _ :: _, _ => rfl
  | _ + 1, [], h => Nat.noConfusion (Nat.le_zero.mp h)
  | m + 1, b :: l, h => congrArg (b :: ·) (padTo_long m l (Nat.le_of_succ_le_succ h))

theorem gf_smp (f : List Bool -> List Bool) (n r1 K : Nat) (x h z gW s2 : List Bool)
    (hx : x.length = n) (hh : h.length = K * n) (hz : z.length = (n + 1 - K) * n) (hg : gW.length = lgC n)
    (hs2 : s2.length = r1) (hK : valB gW = K) (hKn : K <= n + 1) (hr1 : (n + 1) * (f x).length <= r1)
    (hn : nOf (Nl kI) (Nl kI n + (lgC n + r1)) = n) :
    Gf f (x ++ ((h ++ z) ++ (gW ++ s2))) =
      ((h ++ z) ++ (gW ++ s2)) ++ (rT K x h ++ rT (n + 1 - K) (f x) s2) := by
  have hhc : (h ++ z).length = (n + 1) * n := by
    rw [Found.Owf140.lenB_app, hh, hz, <- Found.Owf3.add_mul', Found.Owf379.sub_ok K (n + 1) hKn]
  rw [Gf_at f n r1 x (h ++ z) gW s2 hx hhc hg hs2 hn, hK, Found.Owf99.cl_eq _ _ hKn,
    padTo_long _ s2 (by rw [hs2]; exact hr1), Found.Owf77.rT_app K x h z (by rw [hh, hx])]

theorem sub_self' : forall G : Nat, G - G = 0
  | 0 => rfl
  | G + 1 => (Found.Owf379.ss G G).trans (sub_self' G)

theorem hh_G (Tz : List Bool -> List Bool -> List Bool -> List Bool -> List Bool -> Bool) (lay : List Bool -> Bool)
    (n r1 zl m G C : Nat) :
    hh Tz lay n r1 zl m G C G =
      sumL (fun x => bv (lay x) * sumL (fun s2 => sumL (fun z =>
        sumL (fun h => bv (Tz x s2 z h (rT (m + G) x h))) (allBits ((m + G) * x.length))) (allBits zl) * C)
        (allBits r1)) (allBits n) := by
  unfold hh
  rw [sub_self']
  refine sumL_congr_mem _ _ _ (fun x _ => ?_)
  refine congrArg (fun q => bv (lay x) * q) (sumL_congr_mem _ _ _ (fun s2 _ => ?_))
  refine congrArg (fun q => q * C) (sumL_congr_mem _ _ _ (fun z _ => ?_))
  exact Found.Owf375.HY_top _ x (m + G)

end Found.Owf395

#print axioms Found.Owf395.w0
#print axioms Found.Owf395.s5
#print axioms Found.Owf395.cf_pkQ
#print axioms Found.Owf395.cf_pkW
#print axioms Found.Owf395.cf_Tb
#print axioms Found.Owf395.Tb_val
#print axioms Found.Owf395.padTo_long
#print axioms Found.Owf395.gf_smp
#print axioms Found.Owf395.sub_self'
#print axioms Found.Owf395.hh_G
