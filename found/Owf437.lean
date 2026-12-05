/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 437. found/Owf437 -- one tail of the padded generator
  (T332, Liu--Pass forward for general one-way functions, B6-f 20).

  R decodes descriptions d (|d| <= N) to Gp d, where Gp (u ++ w) = G u ++ w for |u| = N', |w| = e
  and N = N' + e.  Fix the copied tail w.  The decoder Rw u = [|u| = N'] G u sees exactly the
  strings x with x ++ w in the image:
    * img_iff: Nat.ble (kOf R N (x ++ w)) N = Nat.ble (kOf Rw N' x) N';
  the answers of D on x ++ w, moved to the scale N' (outW), err exactly when D errs on x ++ w:
    * err_w: errB (kOf Rw N') outW x = errB (kOf R N) out (x ++ w);
    * ok_w: a test right on the correct answers stays right for Rw;
    * hR_w, hG_w: the decoding hypotheses of Owf429.fwd_errs for Rw;
    * err_sum: the errors on all tails add up to the errors at length N + 1.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf436

namespace Found.Owf437

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp23 (tr)
open Found.Owf1 (count beqL)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf292 (hit kOf)
open Found.Owf342 (okB errB)

def Rw (G : List Bool -> List Bool) (N' : Nat) (u : List Bool) : Option (List Bool) :=
  match Nat.beq u.length N' with
  | true => some (G u)
  | false => none

theorem rw_at (G : List Bool -> List Bool) (N' : Nat) (u : List Bool) (hu : u.length = N') :
    Rw G N' u = some (G u) := by
  unfold Rw
  rw [hu, Found.Owf316.beq_refl']

theorem rw_hit (G : List Bool -> List Bool) (N' : Nat) (x u : List Bool) (h : hit (Rw G N') x u = true) :
    u.length = N' /\ G u = x := by
  cases e : Nat.beq u.length N' with
  | true =>
    have hu := Found.Pnp2.beq_eq _ _ e
    refine And.intro hu ?_
    unfold hit at h
    rw [rw_at G N' u hu] at h
    exact Found.Owf2.beqL_eq _ _ h
  | false =>
    unfold hit Rw at h
    rw [e] at h
    exact absurd h (fun h' => Bool.noConfusion h')

theorem ble_iff (a b c d : Nat) (h1 : a <= b -> c <= d) (h2 : c <= d -> a <= b) : Nat.ble a b = Nat.ble c d := by
  cases e1 : Nat.ble a b with
  | true =>
    cases e2 : Nat.ble c d with
    | true => rfl
    | false =>
      exact absurd (Nat.lt_of_le_of_lt (h1 (Found.Owf48.ble_t _ _ e1)) (Found.Owf48.ble_f _ _ e2)) (Nat.lt_irrefl _)
  | false =>
    cases e2 : Nat.ble c d with
    | true =>
      exact absurd (Nat.lt_of_le_of_lt (h2 (Found.Owf48.ble_t _ _ e2)) (Found.Owf48.ble_f _ _ e1)) (Nat.lt_irrefl _)
    | false => rfl

section
variable (R : List Bool -> Option (List Bool)) (Gp G : List Bool -> List Bool) (N N' e : Nat)
  (hN : N = N' + e)
  (hR : forall d, d.length <= N -> R d = some (Gp d))
  (hlen : forall d, (Gp d).length = d.length + 1)
  (hGl : forall u, (G u).length = u.length + 1)
  (hsp : forall u w, u.length = N' -> w.length = e -> Gp (u ++ w) = G u ++ w)

include hN hR hlen hGl hsp in
theorem img_iff (x w : List Bool) (hx : x.length = N' + 1) (hw : w.length = e) :
    Nat.ble (kOf R N (x ++ w)) N = Nat.ble (kOf (Rw G N') N' x) N' := by
  refine ble_iff _ _ _ _ (fun h => ?_) (fun h => ?_)
  · have ⟨d, hd, hh⟩ := Found.Owf339.kOf_desc R N _ h
    unfold hit at hh
    rw [hR d hd] at hh
    have hg := Found.Owf2.beqL_eq _ _ hh
    have hdl : d.length = N := by
      have e1 := congrArg List.length hg
      rw [hlen, Found.Owf37.len_app, hx, hw] at e1
      rw [hN]
      exact Nat.succ.inj (e1.trans (by generalize N' = a; generalize e = b; lib_nat))
    have hu : (Found.Owf37.tk N' d).length = N' :=
      Found.Owf37.len_tk N' e d (hdl.trans hN)
    have hv : (Found.Owf37.dp N' d).length = e :=
      Found.Owf37.len_dp N' e d (hdl.trans hN)
    have hd2 := Found.Owf37.tk_dp N' d
    rw [<- hd2, hsp _ _ hu hv] at hg
    have hc := Found.Owf37.app_cancel _ _ _ _ (by rw [hGl, hu, hx]) hg
    have hit2 : hit (Rw G N') x (Found.Owf37.tk N' d) = true := by
      unfold hit
      rw [rw_at G N' _ hu, hc.1]
      exact Found.Owf2.beqL_refl x
    exact Nat.le_trans (Found.Owf339.kOf_le _ N' x _ hit2 (Nat.le_of_eq hu)) (Nat.le_of_eq hu)
  · have ⟨u, _, hh⟩ := Found.Owf339.kOf_desc (Rw G N') N' x h
    have ⟨hu, hgu⟩ := rw_hit G N' x u hh
    have hdl : (u ++ w).length = N := by rw [Found.Owf37.len_app, hu, hw, hN]
    have hit2 : hit R (x ++ w) (u ++ w) = true := by
      unfold hit
      rw [hR _ (Nat.le_of_eq hdl), hsp u w hu hw, hgu]
      exact Found.Owf2.beqL_refl _
    exact Nat.le_trans (Found.Owf339.kOf_le R N _ _ hit2 (Nat.le_of_eq hdl)) (Nat.le_of_eq hdl)

def conv (k k' : Nat) (y : List Bool) : List Bool :=
  match beqL y (tr k) with
  | true => tr k'
  | false => [false]

def outW (out : List Bool -> Option (List Bool)) (w x : List Bool) : Option (List Bool) :=
  match out (x ++ w) with
  | none => none
  | some y => some (conv (kOf R N (x ++ w)) (kOf (Rw G N') N' x) y)

theorem false_ne_tr : forall k : Nat, beqL [false] (tr k) = false
  | 0 => rfl
  | _ + 1 => rfl

theorem err_w (out : List Bool -> Option (List Bool)) (w x : List Bool) :
    errB (kOf (Rw G N') N') (outW R G N N' out w) x = errB (kOf R N) out (x ++ w) := by
  unfold errB okB outW
  cases out (x ++ w) with
  | none => rfl
  | some y =>
    show (!(beqL (conv (kOf R N (x ++ w)) (kOf (Rw G N') N' x) y) (tr (kOf (Rw G N') N' x)))) =
      !(beqL y (tr (kOf R N (x ++ w))))
    unfold conv
    cases beqL y (tr (kOf R N (x ++ w))) with
    | true => rw [Found.Owf2.beqL_refl]
    | false => rw [false_ne_tr]

theorem ok_of_err (kv : List Bool -> Nat) (out : List Bool -> Option (List Bool)) (x : List Bool)
    (h : okB kv out x = true) : errB kv out x = false := by
  unfold errB
  rw [h]
  rfl

theorem ok_of_err' (kv : List Bool -> Nat) (out : List Bool -> Option (List Bool)) (x : List Bool)
    (h : errB kv out x = false) : okB kv out x = true := by
  unfold errB at h
  cases e : okB kv out x with
  | true => rfl
  | false => rw [e] at h; exact absurd h (fun h' => Bool.noConfusion h')

include hN hR hlen hGl hsp in
theorem ok_w (out : List Bool -> Option (List Bool)) (T : List Bool -> Bool)
    (hT : forall z, okB (kOf R N) out z = true -> T z = Nat.ble (kOf R N z) N)
    (w x : List Bool) (hx : x.length = N' + 1) (hw : w.length = e)
    (h : okB (kOf (Rw G N') N') (outW R G N N' out w) x = true) :
    T (x ++ w) = Nat.ble (kOf (Rw G N') N' x) N' := by
  have h1 : okB (kOf R N) out (x ++ w) = true := by
    refine ok_of_err' _ _ _ ?_
    rw [<- err_w R G N N' out w x]
    exact ok_of_err _ _ _ h
  rw [hT _ h1]
  exact img_iff R Gp G N N' e hN hR hlen hGl hsp x w hx hw

theorem hR_w (x dd : List Bool) (_hx : x.length = N' + 1) (_hd : dd.length <= N')
    (h : hit (Rw G N') x dd = true) : dd.length = N' /\ G dd = x :=
  rw_hit G N' x dd h

theorem hG_w (s : List Bool) (hs : s.length = N') : hit (Rw G N') (G s) s = true := by
  unfold hit
  rw [rw_at G N' s hs]
  exact Found.Owf2.beqL_refl _

theorem err_sum (out : List Bool -> Option (List Bool)) :
    sumL (fun w => count (errB (kOf (Rw G N') N') (outW R G N N' out w)) (allBits (N' + 1))) (allBits e) =
      count (errB (kOf R N) out) (allBits ((N' + 1) + e)) := by
  rw [Found.Owf8.count_split e (N' + 1)]
  have e1 : sumL (fun w => count (errB (kOf (Rw G N') N') (outW R G N N' out w)) (allBits (N' + 1))) (allBits e) =
      sumL (fun w => sumL (fun x => bv (errB (kOf R N) out (x ++ w))) (allBits (N' + 1))) (allBits e) :=
    Found.Owf18.sumL_congr_mem _ _ _ (fun w _ => by
      rw [<- Found.Owf10.sumL_bv]
      exact Found.Owf18.sumL_congr_mem _ _ _ (fun x _ => congrArg bv (err_w R G N N' out w x)))
  rw [e1, <- Found.Owf14.sumL_swap]
  exact Found.Owf18.sumL_congr_mem _ _ _ (fun x _ => Found.Owf10.sumL_bv _ _)

end

end Found.Owf437

#print axioms Found.Owf437.rw_at
#print axioms Found.Owf437.rw_hit
#print axioms Found.Owf437.ble_iff
#print axioms Found.Owf437.img_iff
#print axioms Found.Owf437.false_ne_tr
#print axioms Found.Owf437.err_w
#print axioms Found.Owf437.ok_of_err
#print axioms Found.Owf437.ok_of_err'
#print axioms Found.Owf437.ok_w
#print axioms Found.Owf437.hR_w
#print axioms Found.Owf437.hG_w
#print axioms Found.Owf437.err_sum
