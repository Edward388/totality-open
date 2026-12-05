/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 371. found/Owf371 -- the guessed-length hashed block on a layer in RMN, no law assumed
  (T332, Liu--Pass forward for general one-way functions, C2e (c) 3).

  Owf370.fg_strong in RMN with the inversion law (Owf156) and the regular law (Owf160,
  cR = (x + 2)^2 + cf as in Owf212), then the localized Goldreich--Levin theorem (Owf87.gl_loc)
  with the law of Owf200 for the computable block function, then the localized hard-core bit
  (Owf203.hc_locU) with the prediction law of Owf167:
    * fg_strongN: StrongOn RMN (FG (kfG lgC) f) (sgL f jf mf);
    * fg_hardN: HardOn on the same part;
    * fg_len: the length bound (FG w) + |w| <= cFG cf;
    * fg_hcN: HcLoc, the inner-product bit fools every distinguisher on the part.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf370
import found.Owf212
import found.Owf203

namespace Found.Owf371

open Found.Pnp3 (PE pe)
open Found.Pnp9 (pow2)
open Found.Owf27 (StrongOWa)
open Found.Owf81 (kI)
open Found.Owf87 (HardOn StrongOn gl_loc)
open Found.Owf91 (FG)
open Found.Owf110 (kfG kfG_le)
open Found.Owf123 (lgC)
open Found.Owf152 (cFG FG_bound)
open Found.Owf155 (RMN)
open Found.Owf185 (Comp)
open Found.Owf203 (HcLoc hc_locU)
open Found.Owf212 (encN cR cR_z cR_r cR_k)
open Found.Owf370 (sgL fg_strong)

theorem fg_strongN (f : List Bool -> List Bool) (Lf : Nat -> Nat)
    (hlf : forall n x, x.length = n -> (f x).length = Lf n) (cf : PE) (hLf : forall n, Lf n <= pe cf n)
    (hw : StrongOWa RMN encN f) (jf mf : Nat -> Nat) (dP : PE)
    (hD : forall n, pow2 (mf n) <= pe dP n * pow2 (jf n)) :
    StrongOn RMN encN (FG (kfG lgC) f) (sgL f jf mf) :=
  fg_strong RMN encN Found.Owf143.encPQu Found.Owf160.encRn f Lf hlf cf (cR cf) hLf
    (cR_z Lf cf hLf) (cR_r cf) (cR_k cf) hw (Found.Owf156.inv_law_n cf)
    (Found.Owf160.reg_law_n kI (cR cf)) jf mf dP hD

theorem fg_hardN (f : List Bool -> List Bool) (hf : Comp f) (Lf : Nat -> Nat)
    (hlf : forall n x, x.length = n -> (f x).length = Lf n) (cf : PE) (hLf : forall n, Lf n <= pe cf n)
    (hw : StrongOWa RMN encN f) (jf mf : Nat -> Nat) (dP : PE)
    (hD : forall n, pow2 (mf n) <= pe dP n * pow2 (jf n)) :
    HardOn RMN encN (FG (kfG lgC) f) (sgL f jf mf) :=
  gl_loc RMN encN (FG (kfG lgC) f) (sgL f jf mf) (fg_strongN f Lf hlf cf hLf hw jf mf dP hD)
    (Found.Owf200.gl_law_FG f hf)

theorem fg_len (f : List Bool -> List Bool) (Lf : Nat -> Nat)
    (hlf : forall n x, x.length = n -> (f x).length = Lf n) (cf : PE) (hLf : forall n, Lf n <= pe cf n) :
    forall n x, x.length = n -> (FG (kfG lgC) f x).length + n <= pe (cFG cf) n := by
  intro n x hx
  have h := FG_bound f Lf hlf cf hLf (kfG lgC) (kfG_le lgC) x
  rw [hx] at h
  exact Nat.le_trans (Nat.add_le_add_left (Nat.le_succ n) _) h

theorem fg_hcN (f : List Bool -> List Bool) (hf : Comp f) (Lf : Nat -> Nat)
    (hlf : forall n x, x.length = n -> (f x).length = Lf n) (cf : PE) (hLf : forall n, Lf n <= pe cf n)
    (hw : StrongOWa RMN encN f) (jf mf : Nat -> Nat) (dP : PE)
    (hD : forall n, pow2 (mf n) <= pe dP n * pow2 (jf n)) :
    HcLoc RMN encN (FG (kfG lgC) f) (sgL f jf mf) :=
  fun D b e => hc_locU RMN encN (FG (kfG lgC) f) (sgL f jf mf) (fg_hardN f hf Lf hlf cf hLf hw jf mf dP hD)
    Found.Owf167.encPn (cFG cf) (fg_len f Lf hlf cf hLf) (Found.Owf167.pred_law_n (cFG cf)) D b e

end Found.Owf371

#print axioms Found.Owf371.fg_strongN
#print axioms Found.Owf371.fg_hardN
#print axioms Found.Owf371.fg_len
#print axioms Found.Owf371.fg_hcN
