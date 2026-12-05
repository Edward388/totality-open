/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 296. found/Owf296 -- the Liu--Pass candidate function and the transfer of
  inversion failures (T332L, Liu--Pass backward, 5).

  fLP w = enc q (body w) with q = tk B w, P = dp B w, l = val q: body is true :: x when
  l <= N, the first l bits of P exist and the decoder R prints x from them, and [] otherwise.
  From an inverter invW for fLP the description proposer invA l x finds the string q of length B
  with value l and returns the first l bits of the second part of invW (enc q (true :: x)).
    * val_inj: val is injective on strings of the same length;
    * firstV_self: the search for the value of q (|q| = B) returns q;
    * transfer: if invW inverts fLP at q ++ P then invA succeeds on (val q, x);
    * fail_le: for |q| = B and val q <= N, the failures of invA at val q on padded P are at most
      the failures of invW on q ++ P;
    * fails_lp: when N + 1 <= 2^B, sumT N (N + 1) <= #{w in {0,1}^(B + N) : invW fails on w}.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf295

namespace Found.Owf296

open Found.Pnp4 (enc)
open Found.Pnp8 (allBits InL allBits_complete allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL invOut)
open Found.Owf2 (beqL_eq beqL_refl and_left and_right)
open Found.Owf6 (sumI)
open Found.Owf8 (sumL count_split)
open Found.Owf37 (tk dp)
open Found.Owf41 (tk_app dp_app)
open Found.Owf219 (fE sE fE_enc sE_enc)
open Found.Owf292 (ltB eqB hit succI fail)
open Found.Owf294 (sumT)
open Found.Owf295 (val cut val_cover)

/-! ## Arithmetic and list facts -/

theorem dbl_ne_odd : forall a b : Nat, a + a = b + b + 1 -> False
  | 0, 0, h => Nat.noConfusion h
  | a + 1, 0, h => by
    have e : a + 1 + (a + 1) = (a + a + 1) + 1 := by lib_nat
    rw [e] at h
    exact Nat.noConfusion (Nat.succ.inj h)
  | 0, b + 1, h => Nat.noConfusion h
  | a + 1, b + 1, h => by
    have e1 : a + 1 + (a + 1) = (a + a) + 1 + 1 := by lib_nat
    have e2 : b + 1 + (b + 1) + 1 = (b + b + 1) + 1 + 1 := by lib_nat
    rw [e1, e2] at h
    exact dbl_ne_odd a b (Nat.succ.inj (Nat.succ.inj h))

theorem dbl_inj : forall a b : Nat, a + a = b + b -> a = b
  | 0, 0, _ => rfl
  | a + 1, 0, h => by
    have e : a + 1 + (a + 1) = (a + a + 1) + 1 := by lib_nat
    rw [e] at h
    exact Nat.noConfusion h
  | 0, b + 1, h => by
    have e : b + 1 + (b + 1) = (b + b + 1) + 1 := by lib_nat
    rw [e] at h
    exact Nat.noConfusion h
  | a + 1, b + 1, h => by
    have e1 : a + 1 + (a + 1) = (a + a) + 1 + 1 := by lib_nat
    have e2 : b + 1 + (b + 1) = (b + b) + 1 + 1 := by lib_nat
    rw [e1, e2] at h
    exact congrArg Nat.succ (dbl_inj a b (Nat.succ.inj (Nat.succ.inj h)))

theorem val_inj : forall (q q' : List Bool), q.length = q'.length -> val q = val q' -> q = q'
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => Nat.noConfusion h
  | _ :: _, [], h, _ => Nat.noConfusion h
  | false :: q, false :: q', hl, hv => by
    have hl' : q.length + 1 = q'.length + 1 := hl
    have hv' : val q + val q = val q' + val q' := hv
    have r := val_inj q q' (Nat.succ.inj hl') (dbl_inj _ _ hv')
    rw [r]
  | true :: q, true :: q', hl, hv => by
    have hl' : q.length + 1 = q'.length + 1 := hl
    have hv' : val q + val q + 1 = val q' + val q' + 1 := hv
    have r := val_inj q q' (Nat.succ.inj hl') (dbl_inj _ _ (Nat.succ.inj hv'))
    rw [r]
  | false :: q, true :: q', _, hv => False.elim (dbl_ne_odd (val q) (val q') hv)
  | true :: q, false :: q', _, hv => False.elim (dbl_ne_odd (val q') (val q) hv.symm)

theorem tk_len_le : forall (l : Nat) (P : List Bool), l <= P.length -> (tk l P).length = l
  | 0, [], _ => rfl
  | 0, _ :: _, _ => rfl
  | l + 1, [], h => by
    have h' : l + 1 <= 0 := h
    cases h'
  | l + 1, _ :: P, h => congrArg Nat.succ (tk_len_le l P (Nat.le_of_succ_le_succ h))

theorem le_of_ltB : forall k m : Nat, ltB k m = true -> k + 1 <= m
  | k, 0, h => Bool.noConfusion ((Found.Owf292.ltB_zero k).symm.trans h)
  | 0, _ + 1, _ => Nat.succ_le_succ (Nat.zero_le _)
  | k + 1, m + 1, h => Nat.succ_le_succ (le_of_ltB k m h)

theorem sumL_le (f g : List Bool -> Nat) : forall A, (forall q, InL q A -> f q <= g q) -> sumL f A <= sumL g A
  | [], _ => Nat.le_refl 0
  | x :: A, h => Nat.add_le_add (sumL_le f g A (fun q hq => h q (Or.inr hq))) (h x (Or.inl rfl))

/-! ## Searching a string by value -/

def firstV (l : Nat) : List (List Bool) -> Option (List Bool)
  | [] => none
  | q :: qs =>
    match Nat.beq (val q) l with
    | true => some q
    | false => firstV l qs

theorem firstV_spec (l : Nat) : forall (L : List (List Bool)) (q : List Bool),
    firstV l L = some q -> InL q L /\ val q = l
  | [], _, h => by
    have e : firstV l [] = none := rfl
    rw [e] at h
    cases h
  | q0 :: qs, q, h => by
    cases hb : Nat.beq (val q0) l with
    | true =>
      have e : firstV l (q0 :: qs) = some q0 := by
        show (match Nat.beq (val q0) l with | true => some q0 | false => firstV l qs) = _
        rw [hb]
      rw [e] at h
      have hq := Option.some.inj h
      rw [<- hq]
      exact And.intro (Or.inl rfl) (Found.Pnp2.beq_eq _ _ hb)
    | false =>
      have e : firstV l (q0 :: qs) = firstV l qs := by
        show (match Nat.beq (val q0) l with | true => some q0 | false => firstV l qs) = _
        rw [hb]
      rw [e] at h
      have r := firstV_spec l qs q h
      exact And.intro (Or.inr r.1) r.2

theorem firstV_some (l : Nat) : forall (L : List (List Bool)) (q : List Bool), InL q L -> val q = l ->
    Exists fun q' => firstV l L = some q'
  | [], _, hq, _ => False.elim hq
  | q0 :: qs, q, hq, hv => by
    cases hb : Nat.beq (val q0) l with
    | true =>
      refine Exists.intro q0 ?_
      show (match Nat.beq (val q0) l with | true => some q0 | false => firstV l qs) = _
      rw [hb]
    | false =>
      have e : firstV l (q0 :: qs) = firstV l qs := by
        show (match Nat.beq (val q0) l with | true => some q0 | false => firstV l qs) = _
        rw [hb]
      rw [e]
      cases hq with
      | inl q1 =>
        rw [<- q1, hv, Found.Owf3.beq_self] at hb
        exact Bool.noConfusion hb
      | inr q1 => exact firstV_some l qs q q1 hv

theorem firstV_self (B : Nat) (q : List Bool) (hq : q.length = B) : firstV (val q) (allBits B) = some q := by
  have hm : InL q (allBits B) := by
    rw [<- hq]
    exact allBits_complete q
  have ⟨q', h'⟩ := firstV_some (val q) (allBits B) q hm rfl
  have r := firstV_spec (val q) (allBits B) q' h'
  have hl : q'.length = q.length := by rw [allBits_len B q' r.1, hq]
  rw [h', val_inj q' q hl r.2]

/-! ## The candidate and the proposer -/

section
variable (R : List Bool -> Option (List Bool)) (B N : Nat) (invW : List Bool -> Option (List Bool))

def inner (q P : List Bool) : List Bool :=
  match ltB (val q) (N + 1) && Nat.beq (tk (val q) P).length (val q) with
  | false => []
  | true =>
    match R (tk (val q) P) with
    | none => []
    | some x => true :: x

def fLP (w : List Bool) : List Bool := enc (tk B w) (inner R N (tk B w) (dp B w))

def invA (l : Nat) (x : List Bool) : Option (List Bool) :=
  match firstV l (allBits B) with
  | none => none
  | some q =>
    match invW (enc q (true :: x)) with
    | none => none
    | some w' => some (tk l (dp B w'))

def failW (w : List Bool) : Bool := !(invOut (fLP R B N) w (invW (fLP R B N w)))

theorem fLP_app (q P : List Bool) (hq : q.length = B) : fLP R B N (q ++ P) = enc q (inner R N q P) := by
  unfold fLP
  rw [<- hq, tk_app, dp_app]

theorem inner_true (q P x : List Bool) (h : inner R N q P = true :: x) :
    Nat.beq (tk (val q) P).length (val q) = true /\ R (tk (val q) P) = some x := by
  cases hc : (ltB (val q) (N + 1) && Nat.beq (tk (val q) P).length (val q)) with
  | false =>
    have e : inner R N q P = [] := by
      show (match ltB (val q) (N + 1) && Nat.beq (tk (val q) P).length (val q) with
        | false => [] | true => match R (tk (val q) P) with | none => [] | some x => true :: x) = []
      rw [hc]
    rw [e] at h
    cases h
  | true =>
    refine And.intro (and_right hc) ?_
    cases hr : R (tk (val q) P) with
    | none =>
      have e : inner R N q P = [] := by
        show (match ltB (val q) (N + 1) && Nat.beq (tk (val q) P).length (val q) with
          | false => [] | true => match R (tk (val q) P) with | none => [] | some x => true :: x) = []
        rw [hc, hr]
      rw [e] at h
      cases h
    | some y =>
      have e : inner R N q P = true :: y := by
        show (match ltB (val q) (N + 1) && Nat.beq (tk (val q) P).length (val q) with
          | false => [] | true => match R (tk (val q) P) with | none => [] | some x => true :: x) = _
        rw [hc, hr]
      rw [e] at h
      have hy := List.cons.inj h
      rw [hy.2]

theorem inner_mk (q P x : List Bool) (hl : ltB (val q) (N + 1) = true) (hlen : (tk (val q) P).length = val q)
    (hr : R (tk (val q) P) = some x) : inner R N q P = true :: x := by
  show (match ltB (val q) (N + 1) && Nat.beq (tk (val q) P).length (val q) with
    | false => [] | true => match R (tk (val q) P) with | none => [] | some x => true :: x) = _
  rw [hl, hlen, Found.Owf3.beq_self]
  show (match R (tk (val q) P) with | none => [] | some x => true :: x) = _
  rw [hr]

theorem transfer (q P x : List Bool) (hq : q.length = B) (hl : ltB (val q) (N + 1) = true)
    (hlen : (tk (val q) P).length = val q) (hr : R (tk (val q) P) = some x)
    (hinv : failW R B N invW (q ++ P) = false) :
    succI R (invA B invW) (val q) x = true := by
  have hf : fLP R B N (q ++ P) = enc q (true :: x) := by
    rw [fLP_app R B N q P hq, inner_mk R N q P x hl hlen hr]
  have hok : invOut (fLP R B N) (q ++ P) (invW (enc q (true :: x))) = true := by
    have e : failW R B N invW (q ++ P) = !(invOut (fLP R B N) (q ++ P) (invW (enc q (true :: x)))) := by
      show (!(invOut (fLP R B N) (q ++ P) (invW (fLP R B N (q ++ P))))) = _
      rw [hf]
    rw [e] at hinv
    cases hc : invOut (fLP R B N) (q ++ P) (invW (enc q (true :: x))) with
    | true => rfl
    | false =>
      rw [hc] at hinv
      exact Bool.noConfusion (hinv : true = false)
  cases hw : invW (enc q (true :: x)) with
  | none =>
    rw [hw] at hok
    exact Bool.noConfusion (hok : false = true)
  | some w' =>
    rw [hw] at hok
    have hok' : beqL (fLP R B N w') (fLP R B N (q ++ P)) = true := hok
    have he : fLP R B N w' = enc q (true :: x) := (beqL_eq _ _ hok').trans hf
    have h1 : tk B w' = q := by
      have a := congrArg fE he
      unfold fLP at a
      rw [fE_enc, fE_enc] at a
      exact a
    have h2 : inner R N (tk B w') (dp B w') = true :: x := by
      have a := congrArg sE he
      unfold fLP at a
      rw [sE_enc, sE_enc] at a
      exact a
    rw [h1] at h2
    have ⟨hb, hrun⟩ := inner_true R N q (dp B w') x h2
    have ea : invA B invW (val q) x = some (tk (val q) (dp B w')) := by
      show (match firstV (val q) (allBits B) with
        | none => none
        | some q' => match invW (enc q' (true :: x)) with | none => none | some w' => some (tk (val q) (dp B w'))) = _
      rw [firstV_self B q hq]
      show (match invW (enc q (true :: x)) with | none => none | some w' => some (tk (val q) (dp B w'))) = _
      rw [hw]
      try rfl
    show (match invA B invW (val q) x with
      | none => false | some d => Nat.beq d.length (val q) && hit R x d) = true
    rw [ea]
    show (Nat.beq (tk (val q) (dp B w')).length (val q) && hit R x (tk (val q) (dp B w'))) = true
    rw [hb]
    show (match R (tk (val q) (dp B w')) with | none => false | some y => beqL y x) = true
    rw [hrun]
    exact beqL_refl x

theorem fail_le (q : List Bool) (hq : q.length = B) (hl : ltB (val q) (N + 1) = true) :
    count (fun P => fail R (invA B invW) (val q) (tk (val q) P)) (allBits N) <=
      count (fun P => failW R B N invW (q ++ P)) (allBits N) := by
  refine Found.Owf18.count_mono_len N _ _ (fun P hP hf0 => ?_)
  have hf : fail R (invA B invW) (val q) (tk (val q) P) = true := hf0
  show failW R B N invW (q ++ P) = true
  have hlen : (tk (val q) P).length = val q := by
    refine tk_len_le (val q) P ?_
    rw [hP]
    exact Nat.le_of_succ_le_succ (le_of_ltB _ _ hl)
  cases hr : R (tk (val q) P) with
  | none =>
    have e : fail R (invA B invW) (val q) (tk (val q) P) = false := by
      show (match R (tk (val q) P) with | none => false | some y => !(succI R (invA B invW) (val q) y)) = false
      rw [hr]
    rw [e] at hf
    exact Bool.noConfusion (hf : false = true)
  | some x =>
    have e : fail R (invA B invW) (val q) (tk (val q) P) = !(succI R (invA B invW) (val q) x) := by
      show (match R (tk (val q) P) with | none => false | some y => !(succI R (invA B invW) (val q) y)) = _
      rw [hr]
    rw [e] at hf
    cases hw : failW R B N invW (q ++ P) with
    | true => rfl
    | false =>
      rw [transfer R B N invW q P x hq hl hlen hr hw] at hf
      exact Bool.noConfusion (hf : false = true)

theorem sumT_eq : forall m, sumT R (invA B invW) N m =
    sumI (fun l => count (fun P => fail R (invA B invW) l (tk l P)) (allBits N)) m
  | 0 => rfl
  | m + 1 => by
    show sumT R (invA B invW) N m + _ = sumI _ m + _
    rw [sumT_eq m]
    try rfl

theorem fails_lp (hB : N + 1 <= pow2 B) :
    sumT R (invA B invW) N (N + 1) <= count (failW R B N invW) (allBits (B + N)) := by
  rw [sumT_eq R B N invW (N + 1), count_split N B]
  refine Nat.le_trans (val_cover N B _ hB) (sumL_le _ _ (allBits B) (fun q hq => ?_))
  have hql : q.length = B := allBits_len B q hq
  show (match ltB (val q) (N + 1) with
    | true => count (fun P => fail R (invA B invW) (val q) (tk (val q) P)) (allBits N)
    | false => 0) <= _
  cases hl : ltB (val q) (N + 1) with
  | false => exact Nat.zero_le _
  | true => exact fail_le R B N invW q hql hl

end

end Found.Owf296

#print axioms Found.Owf296.dbl_ne_odd
#print axioms Found.Owf296.dbl_inj
#print axioms Found.Owf296.val_inj
#print axioms Found.Owf296.tk_len_le
#print axioms Found.Owf296.le_of_ltB
#print axioms Found.Owf296.sumL_le
#print axioms Found.Owf296.firstV_spec
#print axioms Found.Owf296.firstV_some
#print axioms Found.Owf296.firstV_self
#print axioms Found.Owf296.fLP_app
#print axioms Found.Owf296.inner_true
#print axioms Found.Owf296.inner_mk
#print axioms Found.Owf296.transfer
#print axioms Found.Owf296.fail_le
#print axioms Found.Owf296.sumT_eq
#print axioms Found.Owf296.fails_lp
