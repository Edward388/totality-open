/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 76. found/Pnp76 -- the search language L_f is in NP on the register machine
  (toward search-to-decision on the register machine, open lemma O5rm).

  L_f t holds when some certificate w with |w| <= |t| makes the verifier vF f (Pnp74) accept
  enc t w; it is written as a Bool function that runs through all bit lists up to |t|
  (Pnp8 allBits). Proved:
    * anyL_true, anyL_of: a Bool search through a list of lists;
    * upTo_true, upTo_of: the search through all lists of length at most n;
    * lf_inNP: for every F computing f in polynomial time, L_f is in NP_RM (Owf4.InNPrm),
      with certificate bound |w| <= |t| and verifier vF f (Pnp75 v_inP);
    * lf_yes, lf_sound: on enc z (enc p (tr k)), L_f holds exactly when some s with |s| <= k
      gives f (p ++ s) = z (the certificate bound is met because |s| <= k <= |t|).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp75

namespace Found.Pnp76

open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc dbl)
open Found.Pnp8 (allBits InL allBits_complete allBits_len)
open Found.Pnp20 (Ins)
open Found.Pnp23 (tr tr_len)
open Found.Pnp74 (vF)
open Found.Pnp75 (vF_yes vF_no v_inP)
open Found.Owf1 (beqL)
open Found.Owf4 (CompRM InPrm InNPrm)

def anyL (g : List Bool -> Bool) : List (List Bool) -> Bool
  | [] => false
  | w :: ws => g w || anyL g ws

def upTo (g : List Bool -> Bool) : Nat -> Bool
  | 0 => anyL g (allBits 0)
  | n + 1 => upTo g n || anyL g (allBits (n + 1))

theorem or_true_cases (a b : Bool) (h : (a || b) = true) : a = true \/ b = true := by
  cases a with
  | true => exact Or.inl rfl
  | false => exact Or.inr h

theorem or_true_l (a b : Bool) (h : a = true) : (a || b) = true := by rw [h]; rfl

theorem or_true_r (a b : Bool) (h : b = true) : (a || b) = true := by
  rw [h]; cases a with
  | true => rfl
  | false => rfl

theorem anyL_true (g : List Bool -> Bool) : forall ws, anyL g ws = true ->
    Exists fun w => InL w ws /\ g w = true
  | [], h => Bool.noConfusion h
  | w :: ws, h =>
    Or.elim (or_true_cases _ _ h) (fun hw => Exists.intro w (And.intro (Or.inl rfl) hw))
      (fun hr => match anyL_true g ws hr with
        | Exists.intro v hv => Exists.intro v (And.intro (Or.inr hv.1) hv.2))

theorem anyL_of (g : List Bool -> Bool) (w : List Bool) (hw : g w = true) : forall ws, InL w ws -> anyL g ws = true
  | [], h => False.elim h
  | v :: ws, h =>
    Or.elim h (fun e => or_true_l _ _ (by rw [e.symm]; exact hw))
      (fun h' => or_true_r _ _ (anyL_of g w hw ws h'))

theorem upTo_true (g : List Bool -> Bool) : forall n, upTo g n = true ->
    Exists fun w => w.length <= n /\ g w = true
  | 0, h =>
    match anyL_true g (allBits 0) h with
    | Exists.intro w hw => Exists.intro w (And.intro (Nat.le_of_eq (allBits_len 0 w hw.1)) hw.2)
  | n + 1, h =>
    Or.elim (or_true_cases _ _ h)
      (fun h1 => match upTo_true g n h1 with
        | Exists.intro w hw => Exists.intro w (And.intro (Nat.le_succ_of_le hw.1) hw.2))
      (fun h2 => match anyL_true g (allBits (n + 1)) h2 with
        | Exists.intro w hw => Exists.intro w (And.intro (Nat.le_of_eq (allBits_len (n + 1) w hw.1)) hw.2))

theorem le_zero_eq : forall m : Nat, m <= 0 -> m = 0
  | 0, _ => rfl
  | _ + 1, h => absurd h (Nat.not_succ_le_zero _)

theorem le_succ_cases : forall (m n : Nat), m <= n + 1 -> m <= n \/ m = n + 1
  | 0, _, _ => Or.inl (Nat.zero_le _)
  | m + 1, 0, h => Or.inr (congrArg Nat.succ (le_zero_eq m (Nat.le_of_succ_le_succ h)))
  | m + 1, n + 1, h =>
    Or.elim (le_succ_cases m n (Nat.le_of_succ_le_succ h))
      (fun h1 => Or.inl (Nat.succ_le_succ h1)) (fun h2 => Or.inr (congrArg Nat.succ h2))

theorem upTo_of (g : List Bool -> Bool) (w : List Bool) (hw : g w = true) :
    forall n, w.length <= n -> upTo g n = true
  | 0, h => by
    have hc := allBits_complete w
    rw [le_zero_eq _ h] at hc
    exact anyL_of g w hw _ hc
  | n + 1, h =>
    Or.elim (le_succ_cases _ _ h)
      (fun h1 => or_true_l _ _ (upTo_of g w hw n h1))
      (fun h2 => or_true_r _ _ (by
        have hc := allBits_complete w
        rw [h2] at hc
        exact anyL_of g w hw _ hc))

/-- The search language. -/
def Lf (f : List Bool -> List Bool) (t : List Bool) : Bool := upTo (fun w => vF f (enc t w)) t.length

theorem lf_inNP (F : List Ins) (eF : PE) (f : List Bool -> List Bool) (hF : CompRM F eF f) : InNPrm (Lf f) :=
  Exists.intro (vF f) (Exists.intro PE.x (And.intro (v_inP F eF f hF) (fun t =>
    Iff.intro (fun h => upTo_true _ t.length h)
      (fun h => match h with
        | Exists.intro w hw => upTo_of _ w hw.2 t.length hw.1))))

theorem app_len : forall (A B : List Bool), (A ++ B).length = A.length + B.length
  | [], B => (Nat.zero_add B.length).symm
  | _ :: A, B => by
    show (A ++ B).length + 1 = A.length + 1 + B.length
    rw [app_len A B, Nat.add_right_comm]

theorem len_enc_r (x w : List Bool) : w.length <= (enc x w).length := by
  show w.length <= (dbl x ++ (true :: true :: w)).length
  rw [app_len]
  exact Nat.le_trans (Nat.le_add_right w.length 2) (Nat.le_add_left _ _)

theorem lt_or_le' : forall (k m : Nat), k < m \/ m <= k
  | _, 0 => Or.inr (Nat.zero_le _)
  | 0, _ + 1 => Or.inl (Nat.succ_le_succ (Nat.zero_le _))
  | k + 1, m + 1 =>
    Or.elim (lt_or_le' k m) (fun h => Or.inl (Nat.succ_le_succ h)) (fun h => Or.inr (Nat.succ_le_succ h))

/-- Completeness: a short extension s of p with f (p ++ s) = z puts the query in L_f. -/
theorem lf_yes (f : List Bool -> List Bool) (z p s : List Bool) (k : Nat) (hk : s.length <= k)
    (he : beqL z (f (p ++ s)) = true) : Lf f (enc z (enc p (tr k))) = true := by
  have hl : s.length <= (enc z (enc p (tr k))).length := by
    refine Nat.le_trans hk (Nat.le_trans ?_ (len_enc_r z _))
    refine Nat.le_trans (Nat.le_of_eq (tr_len k).symm) (len_enc_r p (tr k))
  exact upTo_of _ s ((vF_yes f z p s k hk).trans he) _ hl

/-- Soundness: a query in L_f has such an extension. -/
theorem lf_sound (f : List Bool -> List Bool) (z p : List Bool) (k : Nat)
    (h : Lf f (enc z (enc p (tr k))) = true) :
    Exists fun s => s.length <= k /\ beqL z (f (p ++ s)) = true :=
  match upTo_true _ _ h with
  | Exists.intro w hw =>
    Or.elim (lt_or_le' k w.length)
      (fun hlt => by
        have e := (vF_no f z p w k hlt).symm.trans hw.2
        exact Bool.noConfusion e)
      (fun hle => Exists.intro w (And.intro hle ((vF_yes f z p w k hle).symm.trans hw.2)))

end Found.Pnp76

#print axioms Found.Pnp76.or_true_cases
#print axioms Found.Pnp76.or_true_l
#print axioms Found.Pnp76.or_true_r
#print axioms Found.Pnp76.anyL_true
#print axioms Found.Pnp76.anyL_of
#print axioms Found.Pnp76.upTo_true
#print axioms Found.Pnp76.le_zero_eq
#print axioms Found.Pnp76.le_succ_cases
#print axioms Found.Pnp76.upTo_of
#print axioms Found.Pnp76.lf_inNP
#print axioms Found.Pnp76.app_len
#print axioms Found.Pnp76.len_enc_r
#print axioms Found.Pnp76.lt_or_le'
#print axioms Found.Pnp76.lf_yes
#print axioms Found.Pnp76.lf_sound
