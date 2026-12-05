/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 286. found/Owf286 -- one-way functions give generators of any polynomial stretch in
  RMN (T332L).

  Iterating the one-bit generator Gpad f of Owf285 (Gk, the standard construction) gives, for every
  polynomial L that is eventually at least 1, an L-bit output from an n-bit seed that fools every
  RMN distinguisher at all large n: owf_prg with the hybrid law of RMN (Owf232.hyb_law_n, Gpad f is
  computed by Owf284.comp_Gpad) in Owf231.stretch_prgN.
    * owf_prg_stretch.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf285

namespace Found.Owf286

open Found.Pnp3 (PE pe)
open Found.Pnp8 (allBits)
open Found.Pnp9 (pow2)
open Found.Owf1 (count)
open Found.Owf3 (acc)
open Found.Owf9 (Gk)
open Found.Owf27 (StrongOWa)
open Found.Owf155 (RMN)
open Found.Owf185 (Comp)
open Found.Owf212 (encN)
open Found.Owf267 (Gpad)

theorem owf_prg_stretch (f : List Bool -> List Bool) (hf : Comp f) (Lf : Nat -> Nat)
    (hlf : forall n x, x.length = n -> (f x).length = Lf n) (cf : PE) (hLf : forall n, Lf n <= pe cf n)
    (hw : StrongOWa RMN encN f) (L : PE) (n1 : Nat) (hL : forall n, n1 <= n -> 1 <= pe L n)
    (D : RMN.Prog) (b e : PE) :
    Exists fun n0 => forall n, n0 <= n -> forall a,
      count (fun s => acc RMN D (pe b n) (encN a (Gk (Gpad f) (pe L n) s))) (allBits n) * pow2 (pe L n) *
          (pe e n + 2) <=
        count (fun u => acc RMN D (pe b n) (encN a u)) (allBits (pe L n)) * pow2 n * (pe e n + 2) +
          pow2 (n + pe L n) :=
  Found.Owf231.stretch_prgN RMN encN (Gpad f) Found.Owf232.encRN L
    (Found.Owf285.owf_prg f hf Lf hlf cf hLf hw)
    (Found.Owf232.hyb_law_n (Gpad f) (Found.Owf284.comp_Gpad f hf Lf hlf cf hLf) (Found.Owf268.len_Gpad f) L)
    n1 hL D b e

end Found.Owf286

#print axioms Found.Owf286.owf_prg_stretch
