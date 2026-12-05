/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 427. found/Owf427 -- the all-real hybrid for Gz as a count of the test on its
  outputs (T332, Liu--Pass forward for general one-way functions, B6-f 10).

  Owf411 for Gz: with the 6-tuple test TbZ (Owf421) the all-real hybrid hh G is the count of
  the layer event and the test on generator outputs Gz f w, times C.
    * tz_gz, hh_countZ.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf426

namespace Found.Owf427

open Found.Pnp4 (enc)
open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Pnp23 (tr)
open Found.Owf1 (count beqL)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf9 (sumL_mulR)
open Found.Owf10 (sumL_bv sumL_congr)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf20 (rT)
open Found.Owf33 (bv_mul)
open Found.Owf123 (lgC)
open Found.Owf387 (hh)
open Found.Owf391 (q6 t3)
open Found.Owf408 (Ev bridge)
open Found.Owf411 (rev3)
open Found.Owf420 (Gz)
open Found.Owf421 (TbZ)

section
variable (f : List Bool -> List Bool) (n r1 : Nat) (Tg : List Bool -> Bool) (Wt g0 : List Bool)

theorem tz_gz (K : Nat) (x h z s2 : List Bool) (hx : x.length = n) (hh : h.length = K * n)
    (hz : z.length = (n + 1 - K) * n) (hg : g0.length = lgC n) (hs2 : s2.length = r1)
    (hK : Found.Owf99.valB g0 = K) (hKn : K <= n + 1) (hfx : (f x).length <= n)
    (hn : Found.Owf48.nOf (Found.Owf58.Nl Found.Owf81.kI) (Found.Owf58.Nl Found.Owf81.kI n + (lgC n + r1)) = n) :
    TbZ Tg (q6 (f x) s2 z h (rT K x h) (t3 g0 (tr (n + 1 - K)) Wt)) =
      Tg (enc (Gz f (x ++ ((h ++ z) ++ (g0 ++ s2)))) (enc Wt [])) := by
  exact Found.Owf421.gz_smp f Tg n r1 K x h z g0 s2 Wt hx hh hz hg hs2 hK hKn hfx hn

theorem hh_countZ (lay : List Bool -> Bool) (m G C L : Nat) (hlf : forall x, x.length = n -> (f x).length = L)
    (hL : L <= n) (hg : g0.length = lgC n) (hK : Found.Owf99.valB g0 = m + G) (hKn : m + G <= n + 1)
    (hsplit : (n + 1) * n = (m + G) * n + (n + 1 - (m + G)) * n)
    (hn : Found.Owf48.nOf (Found.Owf58.Nl Found.Owf81.kI) (Found.Owf58.Nl Found.Owf81.kI n + (lgC n + r1)) = n) :
    hh (fun x s2 z p v => TbZ Tg (q6 (f x) s2 z p v (t3 g0 (tr (n + 1 - (m + G))) Wt))) lay n r1
        ((n + 1 - (m + G)) * n) m G C G =
      count (fun w => Ev lay n (lgC n) g0 w && Tg (enc (Gz f w) (enc Wt [])))
        (allBits (n + ((n + 1) * n + (lgC n + r1)))) * C := by
  rw [Found.Owf395.hh_G, <- sumL_bv,
    sumL_congr _ (fun w => bv (Ev lay n (lgC n) g0 w) * bv (Tg (enc (Gz f w) (enc Wt [])))) (fun w => (bv_mul _ _).symm) _,
    bridge lay n (lgC n) r1 (m + G) (n + 1 - (m + G)) hsplit g0 hg, <- sumL_mulR]
  refine sumL_congr_mem _ _ _ (fun x hx => ?_)
  have hxl := allBits_len n x hx
  rw [Found.Owf10.mul_assoc', sumL_mulR]
  refine congrArg (fun t => bv (lay x) * (t * C)) ?_
  rw [rev3, hxl]
  refine sumL_congr_mem _ _ _ (fun h hh => sumL_congr_mem _ _ _ (fun z hz => sumL_congr_mem _ _ _ (fun s2 hs2 => ?_)))
  have hhl : h.length = (m + G) * n := allBits_len _ h hh
  rw [tz_gz f n r1 Tg Wt g0 (m + G) x h z s2 hxl hhl (allBits_len _ z hz) hg (allBits_len _ s2 hs2) hK hKn
    (by rw [hlf x hxl]; exact hL) hn]

end

end Found.Owf427

#print axioms Found.Owf427.tz_gz
#print axioms Found.Owf427.hh_countZ
