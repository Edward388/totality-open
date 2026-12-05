/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 320. found/Owf320 -- padding keeps weak one-wayness (T332L, weak to strong, 3).

  For f with |f w| <= pe c |w|: an inverter A' for padF c f (Owf318) gives, by the padding law
  (Owf319.pad_inv_law), an inverter A0 for f whose advice is encPQu n [] [] adv; A0 answers as A'
  on every point, and a success of A' on padF c f is a success on f (padF_inj).  So the share of
  points where A' succeeds is at most the share where A0 succeeds, and WeakOWa passes from f to
  padF c f with the same bound q.
    * inv_pad: invOut (padF c f) x r = true -> invOut f x r = true;
    * weak_padF: WeakOWa RMN encN f q -> WeakOWa RMN encN (padF c f) q, and padF c f has output
      length pe c n + pe c n + 2 on inputs of length n (Owf318.len_padF).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf319

namespace Found.Owf320

open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp8 (allBits)
open Found.Owf1 (count beqL invOut)
open Found.Owf2 (beqL_eq beqL_refl)
open Found.Owf18 (WeakOWa count_mono_len)
open Found.Owf143 (encPQu)
open Found.Owf155 (RMN)
open Found.Owf212 (encN)
open Found.Owf318 (padF padF_inj)
open Found.Owf319 (pad_inv_law)

section
variable (c : PE) (f : List Bool -> List Bool) (hb : forall w, (f w).length <= pe c w.length)
include hb

theorem inv_pad (x : List Bool) : forall r : Option (List Bool),
    invOut (padF c f) x r = true -> invOut f x r = true
  | none, h => h
  | some z, h => by
    have e : padF c f z = padF c f x := beqL_eq _ _ h
    have e2 : f z = f x := padF_inj c f hb z x e
    show beqL (f z) (f x) = true
    rw [e2, beqL_refl]

theorem weak_padF (q : PE) (hw : WeakOWa RMN encN f q) : WeakOWa RMN encN (padF c f) q := by
  intro A' eA'
  have ⟨A0, e0, hL⟩ := pad_inv_law c A' eA'
  have ⟨n0, h0⟩ := hw A0 e0
  refine Exists.intro n0 (fun n hn adv => ?_)
  refine Nat.le_trans (Nat.mul_le_mul_right _ ?_) (h0 n hn (encPQu n [] [] adv))
  refine count_mono_len n _ _ (fun x hx hs => ?_)
  have hy : (f x).length <= pe c n := by
    have h := hb x
    rw [hx] at h
    exact h
  have er : RMN.run A0 (pe e0 n) (encN (encPQu n [] [] adv) (f x)) =
      RMN.run A' (pe eA' n) (encN adv (padF c f x)) := by
    have hp : padF c f x = Found.Owf81.padTo (pe c n + pe c n + 2) (enc (f x) []) := by
      unfold padF
      rw [hx]
    rw [hp]
    exact hL n (f x) adv hy
  show invOut f x (RMN.run A0 (pe e0 n) (encN (encPQu n [] [] adv) (f x))) = true
  rw [er]
  exact inv_pad c f hb x _ hs

end

end Found.Owf320

#print axioms Found.Owf320.inv_pad
#print axioms Found.Owf320.weak_padF
