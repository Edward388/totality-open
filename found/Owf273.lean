/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 273. found/Owf273 -- the candidate loop computes the combined generator
  (T332L, P5e computability).

  With F = FG (kfG lgC) f, t1 = t + 1, C = Cc f N t and K0 = K0 N t, the loop candidates are the
  candidates of Owf256 (Gc = Gall) and K0 + 2 steps of gX F from <.., K0+1, 0, .., 0^l, w> leave
  the combined generator output Gfin f N t l w in the accumulator field (gfin_loop; Owf272.it_gX,
  Owf270.foldX_zs).
    * gfin_loop.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf272

namespace Found.Owf273

open Found.Owf20 (zs)
open Found.Owf91 (FG)
open Found.Owf110 (kfG)
open Found.Owf123 (lgC)
open Found.Owf215 (iterL)
open Found.Owf256 (K0 Cc Gall Gfin)
open Found.Owf272 (xst pk gX it_gX p7_xst)

theorem gfin_loop (f : List Bool -> List Bool) (N t l : Nat) (w : List Bool) :
    pk 7 (iterL (gX (FG (kfG lgC) f)) (K0 N t + 1 + 1)
        (xst N (t + 1) (K0 N t + 1) 0 (Cc f N t) (K0 N t) l (zs l) w)) = Gfin f N t l w := by
  rw [it_gX, p7_xst]
  exact Found.Owf270.foldX_zs l _
    (Found.Owf253.allLen_outs (Gall f N t l) l (fun _ s => Found.Owf11.Gk_len _ l s) _ 0 w)

end Found.Owf273

#print axioms Found.Owf273.gfin_loop
