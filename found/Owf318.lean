/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 318. found/Owf318 -- padding a length-bounded function to a fixed output length
  (T332L, weak to strong, 1).

  Yao's direct product (Owf18) cuts the image into blocks, so it needs |f u| to depend on |u|
  only.  For f with |f w| <= pe c |w| put
      padF c f w = padTo (pe c |w| + pe c |w| + 2) (enc (f w) []),
  a string of length pe c |w| + pe c |w| + 2 from which fE reads f w back.
    * app_nil', padTo_app, padTo_ext: padTo (|l| + k) l = l ++ padTo k [];
    * enc_app: enc a [] ++ z = enc a z;
    * len_padF: the output length depends only on |w|;
    * fE_padF: fE (padF c f w) = f w;
    * padF_inj: padF c f w = padF c f w' -> f w = f w'.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf317

namespace Found.Owf318

open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc dbl)
open Found.Owf81 (padTo len_padTo)
open Found.Owf140 (enc_len)
open Found.Owf219 (fE fE_enc)

theorem app_nil' : forall l : List Bool, l ++ [] = l
  | [] => rfl
  | b :: l => congrArg (List.cons b) (app_nil' l)

theorem padTo_app : forall (l r : List Bool) (k : Nat), padTo (l.length + k) (l ++ r) = l ++ padTo k r
  | [], r, k => by
    show padTo (0 + k) r = padTo k r
    rw [Nat.zero_add]
  | b :: l, r, k => by
    show padTo ((l.length + 1) + k) (b :: (l ++ r)) = b :: (l ++ padTo k r)
    rw [Found.Owf255.add_succ_r]
    show padTo ((l.length + k) + 1) (b :: (l ++ r)) = b :: (l ++ padTo k r)
    exact congrArg (List.cons b) (padTo_app l r k)

theorem padTo_ext (l : List Bool) (k : Nat) : padTo (l.length + k) l = l ++ padTo k [] := by
  have e := padTo_app l [] k
  rw [app_nil'] at e
  exact e

theorem enc_app (a z : List Bool) : enc a [] ++ z = enc a z :=
  Found.Owf13.app_assoc' (dbl a) (true :: true :: []) z

def padF (c : PE) (f : List Bool -> List Bool) (w : List Bool) : List Bool :=
  padTo (pe c w.length + pe c w.length + 2) (enc (f w) [])

section
variable (c : PE) (f : List Bool -> List Bool) (hb : forall w, (f w).length <= pe c w.length)
include hb

theorem enc_le (w : List Bool) : (enc (f w) []).length <= pe c w.length + pe c w.length + 2 := by
  rw [enc_len]
  exact Nat.add_le_add_right (Nat.add_le_add (hb w) (hb w)) 2

theorem len_padF (w : List Bool) : (padF c f w).length = pe c w.length + pe c w.length + 2 :=
  len_padTo _ _ (enc_le c f hb w)

theorem fE_padF (w : List Bool) : fE (padF c f w) = f w := by
  have ⟨d, hd⟩ := Found.Owf10.exists_add _ _ (enc_le c f hb w)
  unfold padF
  rw [<- hd, padTo_ext, enc_app, fE_enc]

theorem padF_inj (w w' : List Bool) (h : padF c f w = padF c f w') : f w = f w' := by
  have e := congrArg fE h
  rw [fE_padF c f hb w, fE_padF c f hb w'] at e
  exact e

end

end Found.Owf318

#print axioms Found.Owf318.app_nil'
#print axioms Found.Owf318.padTo_app
#print axioms Found.Owf318.padTo_ext
#print axioms Found.Owf318.enc_app
#print axioms Found.Owf318.enc_le
#print axioms Found.Owf318.len_padF
#print axioms Found.Owf318.fE_padF
#print axioms Found.Owf318.padF_inj
