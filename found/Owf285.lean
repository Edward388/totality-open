/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 285. found/Owf285 -- one-way functions give pseudorandom generators in RMN
  (T332L, the HILL direction, closing P5).

  For a computed f with output lengths Lf (Lf n <= pe cf n) that is strongly one-way in RMN with
  advice encN, the padded combined generator Gpad f is an RMN pseudorandom generator with advice
  in the PRGa sense (Owf9): easy (Owf284.easy_Gpad), stretch one (Owf268.len_Gpad), and fooling
  every RMN distinguisher at all large seed lengths (Owf267.pad_fool).
    * owf_prg.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf284

namespace Found.Owf285

open Found.Pnp3 (PE pe)
open Found.Owf9 (PRGa)
open Found.Owf27 (StrongOWa)
open Found.Owf155 (RMN)
open Found.Owf185 (Comp)
open Found.Owf212 (encN)
open Found.Owf267 (Gpad)

theorem owf_prg (f : List Bool -> List Bool) (hf : Comp f) (Lf : Nat -> Nat)
    (hlf : forall n x, x.length = n -> (f x).length = Lf n) (cf : PE) (hLf : forall n, Lf n <= pe cf n)
    (hw : StrongOWa RMN encN f) : PRGa RMN encN (Gpad f) where
  easy := Found.Owf284.easy_Gpad f hf Lf hlf cf hLf
  stretch := Found.Owf268.len_Gpad f
  fool := Found.Owf267.pad_fool f hf Lf hlf cf hLf hw

end Found.Owf285

#print axioms Found.Owf285.owf_prg
