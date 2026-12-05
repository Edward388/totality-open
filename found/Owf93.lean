/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 93. found/Owf93 -- exact preimage counts of the real and the pseudo block.  For a map
  F on N-bit inputs with outputs of one length and a part P on which F is injective against all
  inputs (P w and F w' = F w give w' = w), the real block R(w, r) = F w, r, <w, r> and the pseudo
  block Q(w, r, c) = F w, r, (c if P w else <w, r>) have preimage counts
      wP(w, r, c) = 1 = wR(w, r)          on P,
      wP(w, r, c) = wR(w, r) + wR(w, r)   off P,
  so the pseudo block gains exactly one bit on P and nothing elsewhere (no entropy inequality is
  needed).  Instance: F = FG kf f (piece 91) and P = the right guesses isolated by their hash
  (piece 92), injective there (iso_unique).

    * RB, PB, wR, wP: the blocks and their preimage counts (over w', r' and the bit c');
    * dec3: splitting the output test; one_of_two: a count of one has a single witness;
    * wR_on, wP_on, wP_off: the counts;
    * sgI, iso_unique: the isolated right guesses and injectivity of FG there.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf92

namespace Found.Owf93

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf9 (sumL_mono sumL_add)
open Found.Owf10 (sumL_bv sumL_congr)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf19 (ip)
open Found.Owf20 (rT)
open Found.Owf33 (bv_mul sumL_mulL)
open Found.Owf37 (tk dp tk_dp len_tk len_dp)
open Found.Owf41 (beqL_app)
open Found.Owf48 (nOf nOf_le)
open Found.Owf58 (Nl len_rT_ge)
open Found.Owf77 (kv)
open Found.Owf81 (padTo padTo_inj kI)
open Found.Owf91 (hG FG FG_dec sgS)
open Found.Owf92 (nIso)

def RB (F : List Bool -> List Bool) (w r : List Bool) : List Bool := F w ++ (r ++ [ip w r])

def PB (F : List Bool -> List Bool) (P : List Bool -> Bool) (w r : List Bool) (c : Bool) : List Bool :=
  F w ++ (r ++ [cond (P w) c (ip w r)])

def wR (F : List Bool -> List Bool) (N : Nat) (w r : List Bool) : Nat :=
  sumL (fun w' => sumL (fun r' => bv (beqL (RB F w' r') (RB F w r))) (allBits N)) (allBits N)

def wP (F : List Bool -> List Bool) (P : List Bool -> Bool) (N : Nat) (w r : List Bool) (c : Bool) : Nat :=
  sumL (fun w' => sumL (fun r' => bv (beqL (PB F P w' r' false) (PB F P w r c)) +
    bv (beqL (PB F P w' r' true) (PB F P w r c))) (allBits N)) (allBits N)

theorem dec3 (A A' r r' : List Bool) (b b' : Bool) (hA : A'.length = A.length) (hr : r'.length = r.length) :
    beqL (A' ++ (r' ++ [b'])) (A ++ (r ++ [b])) = (beqL A' A && (beqL r' r && beqL [b'] [b])) := by
  rw [beqL_app _ _ _ _ hA, beqL_app _ _ _ _ hr]

theorem one_of_two (g : List Bool -> Bool) (n : Nat) (a b : List Bool) (ha : a.length = n) (hb : b.length = n)
    (hga : g a = true) (hgb : g b = true) (h1 : count g (allBits n) = 1) : b = a := by
  cases e : beqL b a with
  | true => exact Found.Owf2.beqL_eq b a e
  | false =>
    exfalso
    have hpt : forall y, bv (beqL y a) + bv (beqL y b) <= bv (g y) := by
      intro y
      cases ea : beqL y a with
      | true =>
        have hy := Found.Owf2.beqL_eq y a ea
        rw [hy, hga]
        cases eb : beqL a b with
        | true =>
          have hab := Found.Owf2.beqL_eq a b eb
          rw [hab, Found.Owf2.beqL_refl] at e
          exact Bool.noConfusion e
        | false => exact Nat.le_refl _
      | false =>
        cases eb : beqL y b with
        | true =>
          have hy := Found.Owf2.beqL_eq y b eb
          rw [hy, hgb]
          exact Nat.le_refl _
        | false => exact Nat.zero_le _
    have hs := sumL_mono _ _ (allBits n) (fun y _ => hpt y)
    rw [sumL_add, sumL_bv, sumL_bv, sumL_bv, Found.Owf2.count_one n a ha, Found.Owf2.count_one n b hb, h1] at hs
    exact Nat.not_succ_le_self 1 hs

section blocks
variable (F : List Bool -> List Bool) (P : List Bool -> Bool) (N : Nat)

/-- On P the real count is one. -/
theorem wR_on (hlen : forall w w', w.length = N -> w'.length = N -> (F w').length = (F w).length)
    (huniq : forall w w', w.length = N -> w'.length = N -> P w = true -> F w' = F w -> w' = w)
    (w r : List Bool) (hw : w.length = N) (hr : r.length = N) (hP : P w = true) : wR F N w r = 1 := by
  have hpt : forall w', InL w' (allBits N) -> sumL (fun r' => bv (beqL (RB F w' r') (RB F w r))) (allBits N) =
      bv (beqL w' w) := by
    intro w' hw'm
    have hw' := allBits_len N w' hw'm
    have hq : forall r', InL r' (allBits N) -> bv (beqL (RB F w' r') (RB F w r)) = bv (beqL w' w) * bv (beqL r' r) := by
      intro r' hr'm
      have hr' := allBits_len N r' hr'm
      rw [bv_mul]
      unfold RB
      rw [dec3 _ _ _ _ _ _ (hlen w w' hw hw') (hr'.trans hr.symm)]
      cases eF : beqL (F w') (F w) with
      | false =>
        cases ew : beqL w' w with
        | false => rfl
        | true =>
          have h := Found.Owf2.beqL_eq w' w ew
          rw [h, Found.Owf2.beqL_refl] at eF
          exact Bool.noConfusion eF
      | true =>
        have h := huniq w w' hw hw' hP (Found.Owf2.beqL_eq _ _ eF)
        rw [h, Found.Owf2.beqL_refl w]
        cases er : beqL r' r with
        | false => rfl
        | true =>
          have h2 := Found.Owf2.beqL_eq r' r er
          rw [h2, Found.Owf2.beqL_refl [ip w r]]
          try rfl
    rw [sumL_congr_mem _ _ _ hq, sumL_mulL (fun r' => bv (beqL r' r)), sumL_bv, Found.Owf2.count_one N r hr,
      Nat.mul_one]
  unfold wR
  rw [sumL_congr_mem _ _ _ hpt, sumL_bv, Found.Owf2.count_one N w hw]

/-- On P the pseudo count is one. -/
theorem wP_on (hlen : forall w w', w.length = N -> w'.length = N -> (F w').length = (F w).length)
    (huniq : forall w w', w.length = N -> w'.length = N -> P w = true -> F w' = F w -> w' = w)
    (w r : List Bool) (c : Bool) (hw : w.length = N) (hr : r.length = N) (hP : P w = true) :
    wP F P N w r c = 1 := by
  have hpt : forall w', InL w' (allBits N) ->
      sumL (fun r' => bv (beqL (PB F P w' r' false) (PB F P w r c)) +
        bv (beqL (PB F P w' r' true) (PB F P w r c))) (allBits N) = bv (beqL w' w) := by
    intro w' hw'm
    have hw' := allBits_len N w' hw'm
    have hq : forall r', InL r' (allBits N) -> bv (beqL (PB F P w' r' false) (PB F P w r c)) +
        bv (beqL (PB F P w' r' true) (PB F P w r c)) = bv (beqL w' w) * bv (beqL r' r) := by
      intro r' hr'm
      have hr' := allBits_len N r' hr'm
      rw [bv_mul]
      unfold PB
      rw [dec3 _ _ _ _ _ _ (hlen w w' hw hw') (hr'.trans hr.symm),
        dec3 _ _ _ _ _ _ (hlen w w' hw hw') (hr'.trans hr.symm)]
      cases eF : beqL (F w') (F w) with
      | false =>
        cases ew : beqL w' w with
        | false => rfl
        | true =>
          have h := Found.Owf2.beqL_eq w' w ew
          rw [h, Found.Owf2.beqL_refl] at eF
          exact Bool.noConfusion eF
      | true =>
        have h := huniq w w' hw hw' hP (Found.Owf2.beqL_eq _ _ eF)
        rw [h, hP, Found.Owf2.beqL_refl w]
        cases er : beqL r' r with
        | false => rfl
        | true =>
          cases c with
          | false => rfl
          | true => rfl
    rw [sumL_congr_mem _ _ _ hq, sumL_mulL (fun r' => bv (beqL r' r)), sumL_bv, Found.Owf2.count_one N r hr,
      Nat.mul_one]
  unfold wP
  rw [sumL_congr_mem _ _ _ hpt, sumL_bv, Found.Owf2.count_one N w hw]

/-- Off P the pseudo count is twice the real count. -/
theorem wP_off (hlen : forall w w', w.length = N -> w'.length = N -> (F w').length = (F w).length)
    (huniq : forall w w', w.length = N -> w'.length = N -> P w = true -> F w' = F w -> w' = w)
    (w r : List Bool) (c : Bool) (hw : w.length = N) (hP : P w = false) :
    wP F P N w r c = wR F N w r + wR F N w r := by
  have hq : forall w', InL w' (allBits N) -> forall r', InL r' (allBits N) ->
      bv (beqL (PB F P w' r' false) (PB F P w r c)) + bv (beqL (PB F P w' r' true) (PB F P w r c)) =
        bv (beqL (RB F w' r') (RB F w r)) + bv (beqL (RB F w' r') (RB F w r)) := by
    intro w' hw'm r' _
    have hw' := allBits_len N w' hw'm
    have eW : PB F P w r c = RB F w r := by
      unfold PB RB
      rw [hP]
      try rfl
    rw [eW]
    cases eP : P w' with
    | false =>
      have e0 : forall c', PB F P w' r' c' = RB F w' r' := by
        intro c'
        unfold PB RB
        rw [eP]
        try rfl
      rw [e0 false, e0 true]
    | true =>
      have hF : beqL (F w') (F w) = false := by
        cases eF : beqL (F w') (F w) with
        | false => rfl
        | true =>
          have h := huniq w' w hw' hw eP (Found.Owf2.beqL_eq _ _ eF).symm
          rw [h, eP] at hP
          exact Bool.noConfusion hP
      have hz : forall (B : List Bool), beqL (F w' ++ B) (F w ++ (r ++ [ip w r])) = false := by
        intro B
        cases eB : beqL (F w' ++ B) (F w ++ (r ++ [ip w r])) with
        | false => rfl
        | true =>
          have h := Found.Owf2.beqL_eq _ _ eB
          have h2 := (Found.Owf37.app_cancel _ _ _ _ (hlen w w' hw hw') h).1
          rw [h2, Found.Owf2.beqL_refl] at hF
          exact Bool.noConfusion hF
      show bv (beqL (F w' ++ (r' ++ [cond (P w') false (ip w' r')])) (F w ++ (r ++ [ip w r]))) +
          bv (beqL (F w' ++ (r' ++ [cond (P w') true (ip w' r')])) (F w ++ (r ++ [ip w r]))) =
        bv (beqL (F w' ++ (r' ++ [ip w' r'])) (F w ++ (r ++ [ip w r]))) +
          bv (beqL (F w' ++ (r' ++ [ip w' r'])) (F w ++ (r ++ [ip w r])))
      rw [hz (r' ++ [cond (P w') false (ip w' r')]), hz (r' ++ [cond (P w') true (ip w' r')]), hz (r' ++ [ip w' r'])]
  unfold wP wR
  rw [← sumL_add]
  refine sumL_congr_mem _ _ _ (fun w' hw' => ?_)
  rw [← sumL_add]
  exact sumL_congr_mem _ _ _ (fun r' hr' => hq w' hw' r' hr')

end blocks

/-- The isolated right guesses. -/
def sgI (f : List Bool -> List Bool) (kf : Nat -> List Bool -> Nat) (N : Nat) (w : List Bool) : Bool :=
  sgS f kf N w &&
    Nat.beq (nIso f (nOf (Nl kI) N) (kf (nOf (Nl kI) N) (dp (nOf (Nl kI) N) w)) (tk (nOf (Nl kI) N) w)
      (dp (nOf (Nl kI) N) w)) 1

/-- FG is injective on the isolated right guesses. -/
theorem iso_unique (f : List Bool -> List Bool) (Lf : Nat -> Nat)
    (hlf : forall n x, x.length = n -> (f x).length = Lf n)
    (kf : Nat -> List Bool -> Nat) (hkf : forall n s, kf n s <= n + 1)
    (w w' : List Bool) (hl : w'.length = w.length) (hs : sgI f kf w.length w = true)
    (he : FG kf f w' = FG kf f w) : w' = w := by
  have hle := nOf_le (Nl kI) w.length (Nat.zero_le _)
  have ⟨r, hr⟩ := Found.Owf10.exists_add _ _ hle
  have hw : w.length = nOf (Nl kI) w.length + ((nOf (Nl kI) w.length + 1) * nOf (Nl kI) w.length + r) :=
    hr.symm.trans (Nat.add_assoc (nOf (Nl kI) w.length) ((nOf (Nl kI) w.length + 1) * nOf (Nl kI) w.length) r)
  have hw' := hl.trans hw
  have hnn : nOf (Nl kI) w'.length = nOf (Nl kI) w.length := by rw [hl]
  have ⟨es, ef, eh⟩ := FG_dec f Lf hlf kf hkf w w' (nOf (Nl kI) w.length) _ _ hw hw'
    rfl hnn (Nat.le_add_right _ _) (Nat.le_add_right _ _) he
  have hi0 : nIso f (nOf (Nl kI) w.length) (kf (nOf (Nl kI) w.length) (dp (nOf (Nl kI) w.length) w))
      (tk (nOf (Nl kI) w.length) w) (dp (nOf (Nl kI) w.length) w) = 1 :=
    Nat.eq_of_beq_eq_true (Found.Owf2.and_right hs)
  generalize nOf (Nl kI) w.length = n at hw hw' es ef eh hi0
  have hx := len_tk n _ w hw
  have hx' := len_tk n _ w' hw'
  have hsl := len_dp n _ w hw
  rw [es] at eh
  have hlen1 : (rT (kf n (dp n w)) (tk n w') (dp n w)).length = (rT (kf n (dp n w)) (tk n w) (dp n w)).length := by
    rw [len_rT_ge _ _ _ (by rw [hx', hsl]; exact Nat.le_trans (Nat.mul_le_mul_right n (hkf n _)) (Nat.le_add_right _ _)),
      len_rT_ge _ _ _ (by rw [hx, hsl]; exact Nat.le_trans (Nat.mul_le_mul_right n (hkf n _)) (Nat.le_add_right _ _))]
  have eT := padTo_inj (n + 1) _ _ hlen1 eh
  have hi := hi0
  have hxx : tk n w' = tk n w := by
    refine one_of_two _ n (tk n w) (tk n w') hx hx' ?_ ?_ hi
    · show (beqL (f (tk n w)) (f (tk n w)) &&
        beqL (rT (kf n (dp n w)) (tk n w) (dp n w)) (rT (kf n (dp n w)) (tk n w) (dp n w))) = true
      rw [Found.Owf2.beqL_refl, Found.Owf2.beqL_refl]
      try rfl
    · show (beqL (f (tk n w')) (f (tk n w)) &&
        beqL (rT (kf n (dp n w)) (tk n w) (dp n w)) (rT (kf n (dp n w)) (tk n w') (dp n w))) = true
      rw [ef, eT, Found.Owf2.beqL_refl, Found.Owf2.beqL_refl]
      try rfl
  rw [← tk_dp n w', ← tk_dp n w, hxx, es]

end Found.Owf93

#print axioms Found.Owf93.dec3
#print axioms Found.Owf93.one_of_two
#print axioms Found.Owf93.wR_on
#print axioms Found.Owf93.wP_on
#print axioms Found.Owf93.wP_off
#print axioms Found.Owf93.iso_unique
