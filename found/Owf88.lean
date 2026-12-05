/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 88. found/Owf88 -- the block with a guessed layer index: FG kf f has the layout of
  Fvar (piece 81) but hashes with kf n x bits instead of the true index kv f n x.  For a guess
  J n (one value per length, J n <= n + 1), on the part
      sgJ : kv f n x = J n
  of the inputs FG equals Fvar, and the part is closed under equal outputs; hence inverting FG
  inside the part inverts Fvar, and the strong one-wayness of Fvar (piece 81) gives StrongOn, and
  with piece 87 the inner product bit is unpredictable on that part.

    * hG, FG, len_hG, FG_dec: the guessed hash, the function and its decoding;
    * sgJ, FG_sig: the part and FG = Fvar on it; pc_congr, kv_congr: the index depends on f x only;
    * inv_trans: an inversion of FG inside the part is an inversion of Fvar;
    * guess_strong: StrongOn (FG J) (sgJ J); guess_hard: HardOn (FG J) (sgJ J).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf87

namespace Found.Owf88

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

/-- The padded hash with a given number of bits. -/
def hG (kf : Nat -> List Bool -> Nat) (n : Nat) (x s : List Bool) : List Bool := padTo (n + 1) (rT (kf n x) x s)

def FG (kf : Nat -> List Bool -> Nat) (f : List Bool -> List Bool) (w : List Bool) : List Bool :=
  ones (nOf (Nl kI) w.length) ++ false ::
    (dp (nOf (Nl kI) w.length) w ++
      (f (tk (nOf (Nl kI) w.length) w) ++
        hG kf (nOf (Nl kI) w.length) (tk (nOf (Nl kI) w.length) w) (dp (nOf (Nl kI) w.length) w)))

theorem len_hG (kf : Nat -> List Bool -> Nat) (hk : forall n x, kf n x <= n + 1) (n : Nat) (x s : List Bool)
    (hx : x.length = n) (hs : (n + 1) * n <= s.length) : (hG kf n x s).length = n + 1 := by
  have hl : (rT (kf n x) x s).length = kf n x := by
    refine len_rT_ge _ _ _ ?_
    rw [hx]
    exact Nat.le_trans (Nat.mul_le_mul_right n (hk n x)) hs
  exact len_padTo (n + 1) _ (Nat.le_trans (Nat.le_of_eq hl) (hk n x))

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

/-- The part where the guess is right. -/
def sgJ (f : List Bool -> List Bool) (J : Nat -> Nat) (N : Nat) (w : List Bool) : Bool :=
  Nat.beq (kv f (nOf (Nl kI) N) (tk (nOf (Nl kI) N) w)) (J (nOf (Nl kI) N))

theorem FG_sig (f : List Bool -> List Bool) (J : Nat -> Nat) (w : List Bool) (h : sgJ f J w.length w = true) :
    Fvar f w = FG (fun n _ => J n) f w := by
  have hk : kv f (nOf (Nl kI) w.length) (tk (nOf (Nl kI) w.length) w) = J (nOf (Nl kI) w.length) :=
    Nat.eq_of_beq_eq_true h
  unfold Fvar FG hV hG
  rw [hk]

theorem pc_congr (f : List Bool -> List Bool) (n : Nat) (x x' : List Bool) (h : f x' = f x) :
    pc f n x' = pc f n x := by
  unfold pc
  rw [h]

theorem kv_congr (f : List Bool -> List Bool) (n : Nat) (x x' : List Bool) (h : f x' = f x) :
    kv f n x' = kv f n x := by
  unfold kv
  rw [pc_congr f n x x' h]

/-- Inside the part, an inversion of FG is an inversion of Fvar. -/
theorem inv_trans (f : List Bool -> List Bool) (Lf : Nat -> Nat)
    (hlf : forall n x, x.length = n -> (f x).length = Lf n)
    (J : Nat -> Nat) (hJ : forall n, J n <= n + 1) (w : List Bool) (hs : sgJ f J w.length w = true)
    (o : Option (List Bool)) (h : invOut (FG (fun n _ => J n) f) w o = true) : invOut (Fvar f) w o = true := by
  cases o with
  | none => exact h
  | some w' =>
    have he : FG (fun n _ => J n) f w' = FG (fun n _ => J n) f w := Found.Owf2.beqL_eq _ _ h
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
    have ⟨_, ef, _⟩ := FG_dec f Lf hlf (fun n _ => J n) (fun n _ => hJ n) w w' (nOf (Nl kI) w.length) _ _ hw hw'
      rfl hnn (Nat.le_add_right _ _) (Nat.le_add_right _ _) he
    have hk : kv f (nOf (Nl kI) w.length) (tk (nOf (Nl kI) w.length) w) = J (nOf (Nl kI) w.length) :=
      Nat.eq_of_beq_eq_true hs
    have hs' : sgJ f J w'.length w' = true := by
      show Nat.beq (kv f (nOf (Nl kI) w'.length) (tk (nOf (Nl kI) w'.length) w')) (J (nOf (Nl kI) w'.length)) = true
      rw [hnn, kv_congr f _ _ _ ef, hk]
      exact Found.Owf18.beq_self _
    show beqL (Fvar f w') (Fvar f w) = true
    rw [FG_sig f J w hs, FG_sig f J w' hs']
    exact h

/-- A guessed index: inversion inside the part where the guess is right is hard. -/
theorem guess_strong (M : OM) (encA : List Bool -> List Bool -> List Bool)
    (encSV : List Bool -> List Bool -> List Bool -> List Bool) (encR : List Bool -> List Bool -> List Bool)
    (f : List Bool -> List Bool) (Lf : Nat -> Nat) (hlf : forall n x, x.length = n -> (f x).length = Lf n)
    (hw : StrongOWa M encA f) (hil : InvLaw M encA encSV) (hrl : RegLaw M encA encR kI)
    (J : Nat -> Nat) (hJ : forall n, J n <= n + 1) :
    StrongOn M encA (FG (fun n _ => J n) f) (sgJ f J) := by
  intro A eA
  cases var_strong_all M encA encSV encR f Lf hlf hw hil hrl A eA with
  | intro n0 hn0 =>
    refine Exists.intro n0 (fun N hN adv => Nat.le_trans (Nat.mul_le_mul_right _ ?_) (hn0 N hN adv))
    refine Found.Owf18.count_mono_len N _ _ (fun w hl hg => ?_)
    have hs := Found.Owf2.and_left hg
    have hi := Found.Owf2.and_right hg
    rw [← hl] at hs
    rw [← FG_sig f J w hs] at hi
    exact inv_trans f Lf hlf J hJ w hs _ hi

/-- With piece 87: the inner product bit is unpredictable where the guess is right. -/
theorem guess_hard (M : OM) (encA : List Bool -> List Bool -> List Bool)
    (encSV : List Bool -> List Bool -> List Bool -> List Bool) (encR : List Bool -> List Bool -> List Bool)
    (f : List Bool -> List Bool) (Lf : Nat -> Nat) (hlf : forall n x, x.length = n -> (f x).length = Lf n)
    (hw : StrongOWa M encA f) (hil : InvLaw M encA encSV) (hrl : RegLaw M encA encR kI)
    (J : Nat -> Nat) (hJ : forall n, J n <= n + 1) (hgl : GLLaw M encA (FG (fun n _ => J n) f)) :
    HardOn M encA (FG (fun n _ => J n) f) (sgJ f J) :=
  gl_loc M encA _ _ (guess_strong M encA encSV encR f Lf hlf hw hil hrl J hJ) hgl

end Found.Owf88

#print axioms Found.Owf88.len_hG
#print axioms Found.Owf88.FG_dec
#print axioms Found.Owf88.FG_sig
#print axioms Found.Owf88.pc_congr
#print axioms Found.Owf88.kv_congr
#print axioms Found.Owf88.inv_trans
#print axioms Found.Owf88.guess_strong
#print axioms Found.Owf88.guess_hard
