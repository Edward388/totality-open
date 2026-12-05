/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 91. found/Owf91 -- the guessed-index block with the guess read from the public seed
  (so that the generator stays computable): FG kf f has the layout of Fvar but hashes with
  kf n s bits, s the seed.  On the part sgS (kv f n x = kf n s) FG equals Fvar and the part is
  closed under equal outputs (equal outputs have equal seeds and equal images), so StrongOn holds
  there; StrongOn passes to smaller parts (strong_mono), and piece 87 gives HardOn on every part
  inside sgS (e.g. the inputs isolated by their hash).

    * hG, FG, len_hG, FG_dec: the hash, the function and its decoding;
    * sgS, FG_sig, inv_trans: the part and the transfer of inversions;
    * guess_strong, strong_mono, guess_hard.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf90

namespace Found.Owf91

open Found.Pnp3 (OM PE pe)
open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL invOut)
open Found.Owf20 (rT)
open Found.Owf27 (StrongOWa GLLaw)
open Found.Owf37 (tk dp len_tk len_dp app_cancel len_app)
open Found.Owf48 (nOf nOf_le)
open Found.Owf57 (InvLaw)
open Found.Owf58 (ones ones_cancel Nl len_rT_ge add_rcancel)
open Found.Owf59 (RegLaw)
open Found.Owf71 (pc)
open Found.Owf77 (kv)
open Found.Owf81 (padTo len_padTo kI hV Fvar var_strong_all)
open Found.Owf87 (StrongOn HardOn gl_loc)

/-- The padded hash whose number of bits is read from the seed. -/
def hG (kf : Nat -> List Bool -> Nat) (n : Nat) (x s : List Bool) : List Bool := padTo (n + 1) (rT (kf n s) x s)

def FG (kf : Nat -> List Bool -> Nat) (f : List Bool -> List Bool) (w : List Bool) : List Bool :=
  ones (nOf (Nl kI) w.length) ++ false ::
    (dp (nOf (Nl kI) w.length) w ++
      (f (tk (nOf (Nl kI) w.length) w) ++
        hG kf (nOf (Nl kI) w.length) (tk (nOf (Nl kI) w.length) w) (dp (nOf (Nl kI) w.length) w)))

theorem len_hG (kf : Nat -> List Bool -> Nat) (hk : forall n x, kf n x <= n + 1) (n : Nat) (x s : List Bool)
    (hx : x.length = n) (hs : (n + 1) * n <= s.length) : (hG kf n x s).length = n + 1 := by
  have hl : (rT (kf n s) x s).length = kf n s := by
    refine len_rT_ge _ _ _ ?_
    rw [hx]
    exact Nat.le_trans (Nat.mul_le_mul_right n (hk n s)) hs
  exact len_padTo (n + 1) _ (Nat.le_trans (Nat.le_of_eq hl) (hk n s))

/-- Decoding: equal outputs give the same seed, equal images and equal padded hashes. -/
theorem FG_dec (f : List Bool -> List Bool) (Lf : Nat -> Nat)
    (hlf : forall n x, x.length = n -> (f x).length = Lf n)
    (kf : Nat -> List Bool -> Nat) (hk : forall n x, kf n x <= n + 1)
    (w w' : List Bool) (n r r' : Nat)
    (hw : w.length = n + r) (hw' : w'.length = n + r')
    (hn : nOf (Nl kI) w.length = n) (hn' : nOf (Nl kI) w'.length = n)
    (hr : (n + 1) * n <= r) (hr' : (n + 1) * n <= r')
    (he : FG kf f w' = FG kf f w) :
    dp n w' = dp n w /\ f (tk n w') = f (tk n w) /\
      hG kf n (tk n w') (dp n w') = hG kf n (tk n w) (dp n w) := by
  unfold FG at he
  rw [hn, hn'] at he
  have ⟨_, e2⟩ := ones_cancel n n _ _ he
  have hx := len_tk n r w hw
  have hx' := len_tk n r' w' hw'
  have hs := len_dp n r w hw
  have hs' := len_dp n r' w' hw'
  have hh := len_hG kf hk n (tk n w) (dp n w) hx (by rw [hs]; exact hr)
  have hh' := len_hG kf hk n (tk n w') (dp n w') hx' (by rw [hs']; exact hr')
  have hlen : (f (tk n w') ++ hG kf n (tk n w') (dp n w')).length =
      (f (tk n w) ++ hG kf n (tk n w) (dp n w)).length := by
    rw [len_app, len_app, hlf n _ hx', hlf n _ hx, hh, hh']
  have htot := congrArg List.length e2
  rw [len_app, len_app (dp n w), hlen] at htot
  have ⟨es, er⟩ := app_cancel _ _ _ _ (add_rcancel _ _ _ htot) e2
  have hfl : (f (tk n w')).length = (f (tk n w)).length := by rw [hlf n _ hx', hlf n _ hx]
  have ⟨ef, eh⟩ := app_cancel _ _ _ _ hfl er
  exact ⟨es, ef, eh⟩

/-- The part where the guess read from the seed is right. -/
def sgS (f : List Bool -> List Bool) (kf : Nat -> List Bool -> Nat) (N : Nat) (w : List Bool) : Bool :=
  Nat.beq (kv f (nOf (Nl kI) N) (tk (nOf (Nl kI) N) w)) (kf (nOf (Nl kI) N) (dp (nOf (Nl kI) N) w))

theorem FG_sig (f : List Bool -> List Bool) (kf : Nat -> List Bool -> Nat) (w : List Bool)
    (h : sgS f kf w.length w = true) : Fvar f w = FG kf f w := by
  have hk : kv f (nOf (Nl kI) w.length) (tk (nOf (Nl kI) w.length) w) =
      kf (nOf (Nl kI) w.length) (dp (nOf (Nl kI) w.length) w) := Nat.eq_of_beq_eq_true h
  unfold Fvar FG hV hG
  rw [hk]

/-- Inside the part, an inversion of FG is an inversion of Fvar. -/
theorem inv_trans (f : List Bool -> List Bool) (Lf : Nat -> Nat)
    (hlf : forall n x, x.length = n -> (f x).length = Lf n)
    (kf : Nat -> List Bool -> Nat) (hkf : forall n s, kf n s <= n + 1) (w : List Bool) (hs : sgS f kf w.length w = true)
    (o : Option (List Bool)) (h : invOut (FG kf f) w o = true) : invOut (Fvar f) w o = true := by
  cases o with
  | none => exact h
  | some w' =>
    have he : FG kf f w' = FG kf f w := Found.Owf2.beqL_eq _ _ h
    have hnn : nOf (Nl kI) w'.length = nOf (Nl kI) w.length := by
      have he2 := he
      unfold FG at he2
      exact (ones_cancel _ _ _ _ he2).1
    have hle := nOf_le (Nl kI) w.length (Nat.zero_le _)
    have hle' := nOf_le (Nl kI) w'.length (Nat.zero_le _)
    rw [hnn] at hle'
    have ⟨r, hr⟩ := Found.Owf10.exists_add _ _ hle
    have ⟨r', hr'⟩ := Found.Owf10.exists_add _ _ hle'
    have hw : w.length = nOf (Nl kI) w.length + ((nOf (Nl kI) w.length + 1) * nOf (Nl kI) w.length + r) :=
      hr.symm.trans (Nat.add_assoc (nOf (Nl kI) w.length) ((nOf (Nl kI) w.length + 1) * nOf (Nl kI) w.length) r)
    have hw' : w'.length = nOf (Nl kI) w.length + ((nOf (Nl kI) w.length + 1) * nOf (Nl kI) w.length + r') :=
      hr'.symm.trans (Nat.add_assoc (nOf (Nl kI) w.length) ((nOf (Nl kI) w.length + 1) * nOf (Nl kI) w.length) r')
    have ⟨es, ef, _⟩ := FG_dec f Lf hlf kf hkf w w' (nOf (Nl kI) w.length) _ _ hw hw'
      rfl hnn (Nat.le_add_right _ _) (Nat.le_add_right _ _) he
    have hk : kv f (nOf (Nl kI) w.length) (tk (nOf (Nl kI) w.length) w) =
        kf (nOf (Nl kI) w.length) (dp (nOf (Nl kI) w.length) w) := Nat.eq_of_beq_eq_true hs
    have hs' : sgS f kf w'.length w' = true := by
      show Nat.beq (kv f (nOf (Nl kI) w'.length) (tk (nOf (Nl kI) w'.length) w'))
        (kf (nOf (Nl kI) w'.length) (dp (nOf (Nl kI) w'.length) w')) = true
      rw [hnn, Found.Owf88.kv_congr f _ _ _ ef, hk, es]
      exact Found.Owf18.beq_self _
    show beqL (Fvar f w') (Fvar f w) = true
    rw [FG_sig f kf w hs, FG_sig f kf w' hs']
    exact h

/-- A guess read from the seed: inversion inside the part where the guess is right is hard. -/
theorem guess_strong (M : OM) (encA : List Bool -> List Bool -> List Bool)
    (encSV : List Bool -> List Bool -> List Bool -> List Bool) (encR : List Bool -> List Bool -> List Bool)
    (f : List Bool -> List Bool) (Lf : Nat -> Nat) (hlf : forall n x, x.length = n -> (f x).length = Lf n)
    (hw : StrongOWa M encA f) (hil : InvLaw M encA encSV) (hrl : RegLaw M encA encR kI)
    (kf : Nat -> List Bool -> Nat) (hkf : forall n s, kf n s <= n + 1) :
    StrongOn M encA (FG kf f) (sgS f kf) := by
  intro A eA
  cases var_strong_all M encA encSV encR f Lf hlf hw hil hrl A eA with
  | intro n0 hn0 =>
    refine Exists.intro n0 (fun N hN adv => Nat.le_trans (Nat.mul_le_mul_right _ ?_) (hn0 N hN adv))
    refine Found.Owf18.count_mono_len N _ _ (fun w hl hg => ?_)
    have hs := Found.Owf2.and_left hg
    have hi := Found.Owf2.and_right hg
    rw [← hl] at hs
    rw [← FG_sig f kf w hs] at hi
    exact inv_trans f Lf hlf kf hkf w hs _ hi

/-- StrongOn passes to smaller parts. -/
theorem strong_mono (M : OM) (encA : List Bool -> List Bool -> List Bool) (f : List Bool -> List Bool)
    (sg sg' : Nat -> List Bool -> Bool) (hsub : forall n x, sg' n x = true -> sg n x = true)
    (h : StrongOn M encA f sg) : StrongOn M encA f sg' := by
  intro A eA
  cases h A eA with
  | intro n0 hn0 =>
    refine Exists.intro n0 (fun n hn adv => Nat.le_trans (Nat.mul_le_mul_right _ ?_) (hn0 n hn adv))
    refine Found.Owf18.count_mono_len n _ _ (fun x _ hg => ?_)
    rw [hsub n x (Found.Owf2.and_left hg)]
    exact Found.Owf2.and_right hg

/-- With piece 87: the inner product bit is unpredictable on every part inside the right guesses. -/
theorem guess_hard (M : OM) (encA : List Bool -> List Bool -> List Bool)
    (encSV : List Bool -> List Bool -> List Bool -> List Bool) (encR : List Bool -> List Bool -> List Bool)
    (f : List Bool -> List Bool) (Lf : Nat -> Nat) (hlf : forall n x, x.length = n -> (f x).length = Lf n)
    (hw : StrongOWa M encA f) (hil : InvLaw M encA encSV) (hrl : RegLaw M encA encR kI)
    (kf : Nat -> List Bool -> Nat) (hkf : forall n s, kf n s <= n + 1)
    (sg' : Nat -> List Bool -> Bool) (hsub : forall n x, sg' n x = true -> sgS f kf n x = true)
    (hgl : GLLaw M encA (FG kf f)) :
    HardOn M encA (FG kf f) sg' :=
  gl_loc M encA _ _ (strong_mono M encA _ _ _ hsub (guess_strong M encA encSV encR f Lf hlf hw hil hrl kf hkf)) hgl

end Found.Owf91

#print axioms Found.Owf91.len_hG
#print axioms Found.Owf91.FG_dec
#print axioms Found.Owf91.FG_sig
#print axioms Found.Owf91.inv_trans
#print axioms Found.Owf91.guess_strong
#print axioms Found.Owf91.strong_mono
#print axioms Found.Owf91.guess_hard
