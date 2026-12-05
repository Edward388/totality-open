/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 202. found/Owf202 -- the guessed-index block is hard on every part inside the right
  guesses, from StrongOWa (Fvar f) directly (T332L, plugging the laws, 2).

  Owf91.guess_strong and guess_hard with the two run laws factored out: the hypothesis is the
  strong one-wayness of Fvar f (Owf201.var_strong_allU gives it from the unbounded laws).
    * guess_strongV, guess_hardV.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf201
import found.Owf91

namespace Found.Owf202

open Found.Pnp3 (OM PE pe)
open Found.Owf27 (StrongOWa GLLaw)
open Found.Owf81 (Fvar)
open Found.Owf87 (StrongOn HardOn gl_loc)
open Found.Owf91 (FG sgS FG_sig inv_trans strong_mono)

theorem guess_strongV (M : OM) (encA : List Bool -> List Bool -> List Bool)
    (f : List Bool -> List Bool) (Lf : Nat -> Nat) (hlf : forall n x, x.length = n -> (f x).length = Lf n)
    (hv : StrongOWa M encA (Fvar f))
    (kf : Nat -> List Bool -> Nat) (hkf : forall n s, kf n s <= n + 1) :
    StrongOn M encA (FG kf f) (sgS f kf) := by
  intro A eA
  cases hv A eA with
  | intro n0 hn0 =>
    refine Exists.intro n0 (fun N hN adv => Nat.le_trans (Nat.mul_le_mul_right _ ?_) (hn0 N hN adv))
    refine Found.Owf18.count_mono_len N _ _ (fun w hl hg => ?_)
    have hs := Found.Owf2.and_left hg
    have hi := Found.Owf2.and_right hg
    rw [← hl] at hs
    rw [← FG_sig f kf w hs] at hi
    exact inv_trans f Lf hlf kf hkf w hs _ hi

theorem guess_hardV (M : OM) (encA : List Bool -> List Bool -> List Bool)
    (f : List Bool -> List Bool) (Lf : Nat -> Nat) (hlf : forall n x, x.length = n -> (f x).length = Lf n)
    (hv : StrongOWa M encA (Fvar f))
    (kf : Nat -> List Bool -> Nat) (hkf : forall n s, kf n s <= n + 1)
    (sg' : Nat -> List Bool -> Bool) (hsub : forall n x, sg' n x = true -> sgS f kf n x = true)
    (hgl : GLLaw M encA (FG kf f)) :
    HardOn M encA (FG kf f) sg' :=
  gl_loc M encA _ _ (strong_mono M encA _ _ _ hsub (guess_strongV M encA f Lf hlf hv kf hkf)) hgl

end Found.Owf202

#print axioms Found.Owf202.guess_strongV
#print axioms Found.Owf202.guess_hardV
