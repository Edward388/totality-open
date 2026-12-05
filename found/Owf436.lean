/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 436. found/Owf436 -- the padded generator GP and its decoder
  (T332, Liu--Pass forward for general one-way functions, B6-f 19).

  The threshold length N = (spl m).2 of errK may fall where N - Nl n < lgC n (n = nOf (Nl kI) N),
  so the seed has no room for the guess word.  The padded generator runs Gz on the first
      Np N = Nl kI (nOf (Nl kI) N) - 1
  bits and copies the rest: GP f d = Gz f (tk (Np |d|) d) ++ dp (Np |d|) d.  For n = n' + 1,
  Np N = n' + ((n'+1) n' + (lgC n' + r1)) with r1 = 2 n' + 2 - lgC n' and nOf (Nl kI) (Np N) = n'.
    * nOf_eq, Np, nOf_Np, Np_form, Np_le, GP, len_GP, GP_split;
    * comp_GP: Comp f gives Comp (fun d => true :: GP f d);
    * dec_GP: a decoder program with Rdec I Q m d = GP f d whenever |d| <= m.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf435

namespace Found.Owf436

open Found.Pnp3 (PE pe pe_mono)
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf37 (tk dp)
open Found.Owf48 (nOf)
open Found.Owf58 (Nl)
open Found.Owf81 (kI)
open Found.Owf123 (lgC)
open Found.Owf147 (tr_len)
open Found.Owf185 (Comp)
open Found.Owf219 (CompF cf_comp cf_ext)
open Found.Owf420 (Gz)

theorem nOf_eq (L : Nat -> Nat) (hm : forall a b, a <= b -> L a <= L b) (hL : forall n, n <= L n)
    (i k : Nat) (h1 : L i <= k) (h2 : k < L (i + 1)) : nOf L k = i := by
  have hi : i <= nOf L k := Found.Owf48.nOf_ge L k i h1 (Nat.le_trans (hL i) h1)
  cases Nat.lt_or_ge (nOf L k) (i + 1) with
  | inl h => exact Nat.le_antisymm (Nat.le_of_lt_succ h) hi
  | inr h =>
    have h0 : L 0 <= k := Nat.le_trans (hm 0 i (Nat.zero_le i)) h1
    exact absurd (Nat.lt_of_lt_of_le h2 (Nat.le_trans (hm _ _ h) (Found.Owf48.nOf_le L k h0))) (Nat.lt_irrefl _)

theorem nl_id (n : Nat) : n <= Nl kI n := Nat.le_add_right n _

def Np (N : Nat) : Nat := Nl kI (nOf (Nl kI) N) - 1

theorem nl_succ (n : Nat) : Nl kI (n + 1) = (n + ((n + 1) * n + (n + n + 2))) + 1 := by
  show (n + 1) + (n + 1 + 1) * (n + 1) = _
  lib_nat

theorem Np_at (N n : Nat) (hn : nOf (Nl kI) N = n + 1) : Np N = n + ((n + 1) * n + (n + n + 2)) := by
  unfold Np
  rw [hn, nl_succ]
  rfl

theorem nOf_Np (N n : Nat) (hn : nOf (Nl kI) N = n + 1) : nOf (Nl kI) (Np N) = n := by
  rw [Np_at N n hn]
  refine nOf_eq (Nl kI) (Found.Owf123.Nl_mono) nl_id n _ ?_ ?_
  · show n + (n + 1) * n <= _
    exact Nat.add_le_add_left (Nat.le_add_right _ _) n
  · rw [nl_succ]
    exact Nat.lt_succ_self _

theorem Np_form (N n : Nat) (hn : nOf (Nl kI) N = n + 1) :
    Np N = n + ((n + 1) * n + (lgC n + (n + n + 2 - lgC n))) := by
  rw [Np_at N n hn, Found.Owf379.sub_ok _ _ (Found.Owf123.lgC_le n)]

theorem Np_le (N : Nat) : Np N <= N :=
  Nat.le_trans (Found.Owf379.sub_le' _ 1) (Found.Owf48.nOf_le (Nl kI) N (Nat.zero_le N))

section
variable (f : List Bool -> List Bool)

def GP (d : List Bool) : List Bool := Gz f (tk (Np d.length) d) ++ dp (Np d.length) d

theorem len_GP (d : List Bool) : (GP f d).length = d.length + 1 := by
  unfold GP
  rw [Found.Owf37.len_app, Found.Owf420.len_Gz]
  have e := congrArg List.length (Found.Owf37.tk_dp (Np d.length) d)
  rw [Found.Owf37.len_app] at e
  refine Eq.trans ?_ (congrArg (· + 1) e)
  generalize (tk (Np d.length) d).length = a
  generalize (dp (Np d.length) d).length = b
  lib_nat

theorem GP_split (N : Nat) (u w : List Bool) (hu : u.length = Np N) (hw : (u ++ w).length = N) :
    GP f (u ++ w) = Gz f u ++ w := by
  unfold GP
  rw [hw, Found.Owf44.tk_app' _ u w hu, Found.Owf44.dp_app' _ u w hu]

theorem cf_Np (P : List Bool -> Prop) : CompF P (fun d => tr (Np d.length)) := by
  have h := cf_comp P Found.Owf220.IsU (fun o => tr o.length) (fun u => tr (nOf (Nl kI) u.length))
    (Found.Owf222.cf_len P) (Found.Owf282.cf_nOf (Nl kI) (Found.Owf220.cf_poly Found.Owf279.nlP))
    (fun o _ => Exists.intro _ rfl)
  have h2 := cf_comp P Found.Owf220.IsU _ (fun u => tr (pe Found.Owf279.nlP u.length)) h
    (Found.Owf220.cf_poly Found.Owf279.nlP) (fun _ _ => Exists.intro _ rfl)
  have h3 := Found.Owf275.cf_dp2 P _ _ (Found.Owf274.cf_one P) h2 (fun _ => 1) (fun _ _ => rfl)
  exact cf_ext P _ _ h3 (fun d _ => by
    show tr (Nl kI (nOf (Nl kI) d.length) - 1) =
      dp 1 (tr (pe Found.Owf279.nlP (tr (nOf (Nl kI) (tr d.length).length)).length))
    rw [tr_len, tr_len, Found.Owf391.dp_tr]
    rfl)

variable (hf : Comp f)
include hf

theorem comp_GP : Comp (fun d => true :: GP f d) := by
  have cn := cf_Np (fun _ => True)
  have ct : CompF (fun _ => True) (fun d => tk (Np d.length) d) :=
    Found.Owf275.cf_tk2 _ _ _ cn (Found.Owf219.cf_id _) (fun d => Np d.length) (fun _ _ => rfl)
  have cd : CompF (fun _ => True) (fun d => dp (Np d.length) d) :=
    Found.Owf275.cf_dp2 _ _ _ cn (Found.Owf219.cf_id _) (fun d => Np d.length) (fun _ _ => rfl)
  have cg : CompF (fun _ => True) (fun d => Found.Owf435.GzT f (tk (Np d.length) d)) :=
    cf_comp _ (fun _ => True) _ _ ct (Found.Owf435.cf_GzT f _ hf) (fun _ _ => trivial)
  have c := Found.Owf274.cf_app2 _ _ _ cg cd
  exact Found.Owf307.comp_of_cf _ (cf_ext _ _ _ c (fun d _ => by
    show true :: (Gz f (tk (Np d.length) d) ++ dp (Np d.length) d) =
      Found.Owf435.GzT f (tk (Np d.length) d) ++ dp (Np d.length) d
    rw [Found.Owf435.GzT_eq]
    rfl))

theorem dec_GP : Exists fun I : List Found.Pnp20.Ins => Exists fun Q : PE =>
    forall m d, d.length <= m -> Found.Owf301.Rdec I Q m d = some (GP f d) := by
  have ⟨Fs, cf, hF⟩ := comp_GP f hf
  refine Exists.intro (Found.Owf132.CompN Fs cf) (Exists.intro (Found.Owf311.QN Fs.length cf .x) ?_)
  intro m d hd
  have hb := Found.Owf311.qn_bnd Fs.length cf .x m d.length hd
  have e := Found.Owf132.compN_eq Fs cf m d _ hb
  have hr : Found.Owf125.frun Fs (pe cf m) d = some (true :: GP f d) :=
    Found.Owf353.opt_mono Fs _ _ d _ (hF d) (pe_mono _ _ hd cf)
  show (match Found.Owf170.optL (Found.Owf4.resRM (Found.Owf132.CompN Fs cf) (pe (Found.Owf311.QN Fs.length cf .x) m)
      (enc d (tr m))) with
    | [] => none
    | false :: _ => none
    | true :: x => some x) = some (GP f d)
  rw [e, hr]
  rfl

end

end Found.Owf436

#print axioms Found.Owf436.nOf_eq
#print axioms Found.Owf436.nl_succ
#print axioms Found.Owf436.Np_at
#print axioms Found.Owf436.nOf_Np
#print axioms Found.Owf436.Np_form
#print axioms Found.Owf436.Np_le
#print axioms Found.Owf436.len_GP
#print axioms Found.Owf436.GP_split
#print axioms Found.Owf436.cf_Np
#print axioms Found.Owf436.comp_GP
#print axioms Found.Owf436.dec_GP
