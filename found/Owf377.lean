/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 377. found/Owf377 -- the hard-core bit on every part inside the admissible part,
  in RMN with no law assumed (T332, Liu--Pass forward for general one-way functions, C2e (c) 5).

  Owf376.fg_strongB in RMN (laws of Owf156, Owf160 as in Owf371), passed to any part sg inside
  sgB f jf dP (Owf376.strong_mono), then Owf87.gl_loc and Owf203.hc_locU:
    * fg_strongBN: StrongOn RMN (FG (kfG lgC) f) sg;
    * fg_hcBN: HcLoc RMN (FG (kfG lgC) f) sg.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf376
import found.Owf371

namespace Found.Owf377

open Found.Pnp3 (PE pe)
open Found.Owf27 (StrongOWa)
open Found.Owf81 (kI)
open Found.Owf87 (StrongOn gl_loc)
open Found.Owf91 (FG)
open Found.Owf110 (kfG)
open Found.Owf123 (lgC)
open Found.Owf152 (cFG)
open Found.Owf155 (RMN)
open Found.Owf185 (Comp)
open Found.Owf203 (HcLoc hc_locU)
open Found.Owf212 (encN cR cR_z cR_r cR_k)
open Found.Owf376 (sgB fg_strongB strong_mono)

theorem fg_strongBN (f : List Bool -> List Bool) (Lf : Nat -> Nat)
    (hlf : forall n x, x.length = n -> (f x).length = Lf n) (cf : PE) (hLf : forall n, Lf n <= pe cf n)
    (hw : StrongOWa RMN encN f) (jf : Nat -> Nat) (dP : PE) (sg : Nat -> List Bool -> Bool)
    (hsg : forall N w, sg N w = true -> sgB f jf dP N w = true) :
    StrongOn RMN encN (FG (kfG lgC) f) sg :=
  strong_mono RMN encN _ sg (sgB f jf dP) hsg
    (fg_strongB RMN encN Found.Owf143.encPQu Found.Owf160.encRn f Lf hlf cf (cR cf) hLf
      (cR_z Lf cf hLf) (cR_r cf) (cR_k cf) hw (Found.Owf156.inv_law_n cf)
      (Found.Owf160.reg_law_n kI (cR cf)) jf dP)

theorem fg_hcBN (f : List Bool -> List Bool) (hf : Comp f) (Lf : Nat -> Nat)
    (hlf : forall n x, x.length = n -> (f x).length = Lf n) (cf : PE) (hLf : forall n, Lf n <= pe cf n)
    (hw : StrongOWa RMN encN f) (jf : Nat -> Nat) (dP : PE) (sg : Nat -> List Bool -> Bool)
    (hsg : forall N w, sg N w = true -> sgB f jf dP N w = true) :
    HcLoc RMN encN (FG (kfG lgC) f) sg :=
  fun D b e => hc_locU RMN encN (FG (kfG lgC) f) sg
    (gl_loc RMN encN (FG (kfG lgC) f) sg (fg_strongBN f Lf hlf cf hLf hw jf dP sg hsg)
      (Found.Owf200.gl_law_FG f hf))
    Found.Owf167.encPn (cFG cf) (Found.Owf371.fg_len f Lf hlf cf hLf) (Found.Owf167.pred_law_n (cFG cf)) D b e

end Found.Owf377

#print axioms Found.Owf377.fg_strongBN
#print axioms Found.Owf377.fg_hcBN
