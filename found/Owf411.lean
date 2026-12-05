/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 411. found/Owf411 -- the all-real hybrid counts the test on generator outputs of the
  event (T332, Liu--Pass forward for general one-way functions, B6 5).

  With the 6-tuple test Tb Tg (Owf395) and the advice W = <g0, 1^d, Wt>, d = n + 1 - K, the
  all-real hybrid hh G of Owf387 is C times the number of seeds of the event Ev (layer and guess
  word g0, valB g0 = K) whose generator output passes T o = Tg <o, Wt>:
    * rev3: reversing three nested sums;
    * tz_gf: the test on one hybrid sample is T on the generator output;
    * hh_count: hh G = #(Ev and T o Gf) C.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf410

namespace Found.Owf411

open Found.Pnp4 (enc)
open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Pnp23 (tr)
open Found.Owf1 (count beqL)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf9 (sumL_mulR)
open Found.Owf10 (sumL_bv sumL_congr)
open Found.Owf14 (sumL_swap)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf20 (rT)
open Found.Owf33 (bv_mul)
open Found.Owf123 (lgC)
open Found.Owf379 (Gf)
open Found.Owf387 (hh)
open Found.Owf391 (q6 t3)
open Found.Owf395 (Tb)
open Found.Owf408 (Ev bridge)

theorem rev3 (F : List Bool -> List Bool -> List Bool -> Nat) (A B C : List (List Bool)) :
    sumL (fun a => sumL (fun b => sumL (fun c => F a b c) C) B) A =
      sumL (fun c => sumL (fun b => sumL (fun a => F a b c) A) B) C := by
  rw [sumL_congr _ _ (fun a => sumL_swap (fun b c => F a b c) C B) A]
  rw [sumL_swap (fun a c => sumL (fun b => F a b c) B) C A]
  exact sumL_congr _ _ (fun c => sumL_swap (fun a b => F a b c) B A) C

section
variable (f : List Bool -> List Bool) (n r1 : Nat) (Tg : List Bool -> Bool) (Wt g0 : List Bool)

theorem tz_gf (K : Nat) (x h z s2 : List Bool) (hx : x.length = n) (hh : h.length = K * n)
    (hz : z.length = (n + 1 - K) * n) (hg : g0.length = lgC n) (hs2 : s2.length = r1)
    (hK : Found.Owf99.valB g0 = K) (hKn : K <= n + 1) (hr1 : (n + 1) * (f x).length <= r1)
    (hn : Found.Owf48.nOf (Found.Owf58.Nl Found.Owf81.kI) (Found.Owf58.Nl Found.Owf81.kI n + (lgC n + r1)) = n) :
    Tb Tg (q6 (f x) s2 z h (rT K x h) (t3 g0 (tr (n + 1 - K)) Wt)) =
      Tg (enc (Gf f (x ++ ((h ++ z) ++ (g0 ++ s2)))) (enc Wt [])) := by
  rw [Found.Owf395.Tb_val, Found.Owf395.gf_smp f n r1 K x h z g0 s2 hx hh hz hg hs2 hK hKn hr1 hn]

theorem hh_count (lay : List Bool -> Bool) (m G C L : Nat) (hlf : forall x, x.length = n -> (f x).length = L)
    (hr1 : (n + 1) * L <= r1) (hg : g0.length = lgC n) (hK : Found.Owf99.valB g0 = m + G) (hKn : m + G <= n + 1)
    (hsplit : (n + 1) * n = (m + G) * n + (n + 1 - (m + G)) * n)
    (hn : Found.Owf48.nOf (Found.Owf58.Nl Found.Owf81.kI) (Found.Owf58.Nl Found.Owf81.kI n + (lgC n + r1)) = n) :
    hh (fun x s2 z p v => Tb Tg (q6 (f x) s2 z p v (t3 g0 (tr (n + 1 - (m + G))) Wt))) lay n r1
        ((n + 1 - (m + G)) * n) m G C G =
      count (fun w => Ev lay n (lgC n) g0 w && Tg (enc (Gf f w) (enc Wt [])))
        (allBits (n + ((n + 1) * n + (lgC n + r1)))) * C := by
  rw [Found.Owf395.hh_G, <- sumL_bv,
    sumL_congr _ (fun w => bv (Ev lay n (lgC n) g0 w) * bv (Tg (enc (Gf f w) (enc Wt [])))) (fun w => (bv_mul _ _).symm) _,
    bridge lay n (lgC n) r1 (m + G) (n + 1 - (m + G)) hsplit g0 hg, <- sumL_mulR]
  refine sumL_congr_mem _ _ _ (fun x hx => ?_)
  have hxl := allBits_len n x hx
  rw [Found.Owf10.mul_assoc', sumL_mulR]
  refine congrArg (fun t => bv (lay x) * (t * C)) ?_
  rw [rev3, hxl]
  refine sumL_congr_mem _ _ _ (fun h hh => sumL_congr_mem _ _ _ (fun z hz => sumL_congr_mem _ _ _ (fun s2 hs2 => ?_)))
  have hhl : h.length = (m + G) * n := allBits_len _ h hh
  rw [tz_gf f n r1 Tg Wt g0 (m + G) x h z s2 hxl hhl (allBits_len _ z hz) hg (allBits_len _ s2 hs2) hK hKn
    (by rw [hlf x hxl]; exact hr1) hn]

end

end Found.Owf411

#print axioms Found.Owf411.rev3
#print axioms Found.Owf411.tz_gf
#print axioms Found.Owf411.hh_count
