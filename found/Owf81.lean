/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 81. found/Owf81 -- the known-layer seeded function on every input length:
      Fvar f w = 1^n 0 ++ s ++ f x ++ pad_(n+1)(rT (kv x) x s),
  n = nOf (Nl kI) |w| (kI n = n, so the seed s has at least (n+1) n bits), x the first n bits of w;
  the hash is padded with zeros to the fixed length n + 1. With no regularity assumption,
  StrongOWa f, InvLaw and RegLaw give StrongOWa (Fvar f).

    * padTo, len_padTo, padTo_inj, beqL_pad: zero padding to a fixed length;
    * rT_app_le: the hash reads only the first k |t| seed bits (seed at least that long);
    * kI, hV, Fvar, Fvar_eq, Fvar_dec: the function, its form on x s s1 and its decoding;
    * okVP, okVP_inv, var_strongP: piece 80 with the padded hash;
    * pt_boundV, var_strong_all: inverting Fvar on x s0 s1 inverts F_n on (s0, x); StrongOWa (Fvar f).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf80

namespace Found.Owf81

open Found.Pnp3 (OM PE pe comp pe_comp pe_mono)
open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL invOut)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf9 (sumL_mono sumL_mulR)
open Found.Owf10 (sumL_bv sumL_congr)
open Found.Owf14 (sumL_swap)
open Found.Owf20 (rT)
open Found.Owf27 (StrongOWa)
open Found.Owf37 (tk dp len_tk len_dp app_cancel len_app)
open Found.Owf44 (tk_app' dp_app')
open Found.Owf48 (nOf nOf_le nOf_max nOf_ge)
open Found.Owf57 (InvLaw)
open Found.Owf58 (ones ones_cancel Nl len_rT_ge add_rcancel)
open Found.Owf59 (RegLaw NlB Nl_bound Nl_ge)
open Found.Owf72 (sumN)
open Found.Owf77 (kv kv_le)
open Found.Owf79 (sumN_mono var_inv)
open Found.Owf80 (sumL_le_mul sumN_le_mul var_fin)

def padTo : Nat -> List Bool -> List Bool
  | 0, l => l
  | m + 1, [] => false :: padTo m []
  | m + 1, b :: l => b :: padTo m l

theorem len_padTo : forall (m : Nat) (l : List Bool), l.length <= m -> (padTo m l).length = m
  | 0, _, h => Nat.le_antisymm h (Nat.zero_le _)
  | m + 1, [], _ => congrArg Nat.succ (len_padTo m [] (Nat.zero_le m))
  | m + 1, _ :: l, h => congrArg Nat.succ (len_padTo m l (Nat.le_of_succ_le_succ h))

theorem padTo_inj : forall (m : Nat) (l l' : List Bool), l.length = l'.length -> padTo m l = padTo m l' -> l = l'
  | 0, _, _, _, h => h
  | _ + 1, [], [], _, _ => rfl
  | _ + 1, [], _ :: _, hl, _ => Nat.noConfusion hl
  | _ + 1, _ :: _, [], hl, _ => Nat.noConfusion hl
  | m + 1, b :: l, b' :: l', hl, h => by
    have ⟨e1, e2⟩ := List.cons.inj h
    rw [e1, padTo_inj m l l' (Nat.succ.inj hl) e2]

theorem beqL_pad (m : Nat) (l l' : List Bool) (hl : l'.length = l.length) :
    beqL (padTo m l') (padTo m l) = beqL l' l := by
  cases e : beqL l' l with
  | true => rw [Found.Owf2.beqL_eq _ _ e, Found.Owf2.beqL_refl]
  | false =>
    cases e2 : beqL (padTo m l') (padTo m l) with
    | false => rfl
    | true =>
      have h := padTo_inj m l' l hl (Found.Owf2.beqL_eq _ _ e2)
      rw [h, Found.Owf2.beqL_refl] at e
      exact Bool.noConfusion e

theorem rT_app_le (k : Nat) : forall (t a b : List Bool), k * t.length <= a.length -> rT k t (a ++ b) = rT k t a
  | [], _, _, _ => rfl
  | true :: t, a, b, h => by
    have h' : k * t.length + k <= a.length := h
    have hk : k <= a.length := Nat.le_trans (Nat.le_add_left k _) h'
    have ⟨m, hm⟩ := Found.Owf10.exists_add k a.length hk
    have hd : (List.drop k a).length = m := Found.Owf77.len_drop k a m hm.symm
    have hd' : k * t.length <= (List.drop k a).length := by
      rw [hd]
      have h2 : k + k * t.length <= k + m := by
        rw [hm]
        exact Nat.le_trans (Nat.le_of_eq (Nat.add_comm _ _)) h'
      exact Found.Owf3.add_cancel_le k _ _ h2
    show Found.Owf19.xorL (List.take k (a ++ b)) (rT k t (List.drop k (a ++ b))) =
      Found.Owf19.xorL (List.take k a) (rT k t (List.drop k a))
    rw [Found.Owf77.take_app k a b hk, Found.Owf77.drop_app k a b hk, rT_app_le k t (List.drop k a) b hd']
  | false :: t, a, b, h => by
    have h' : k * t.length + k <= a.length := h
    have hk : k <= a.length := Nat.le_trans (Nat.le_add_left k _) h'
    have ⟨m, hm⟩ := Found.Owf10.exists_add k a.length hk
    have hd : (List.drop k a).length = m := Found.Owf77.len_drop k a m hm.symm
    have hd' : k * t.length <= (List.drop k a).length := by
      rw [hd]
      have h2 : k + k * t.length <= k + m := by
        rw [hm]
        exact Nat.le_trans (Nat.le_of_eq (Nat.add_comm _ _)) h'
      exact Found.Owf3.add_cancel_le k _ _ h2
    show rT k t (List.drop k (a ++ b)) = rT k t (List.drop k a)
    rw [Found.Owf77.drop_app k a b hk, rT_app_le k t (List.drop k a) b hd']

abbrev kI (n : Nat) : Nat := n

/-- The padded known-layer hash. -/
def hV (f : List Bool -> List Bool) (n : Nat) (x s : List Bool) : List Bool := padTo (n + 1) (rT (kv f n x) x s)

def Fvar (f : List Bool -> List Bool) (w : List Bool) : List Bool :=
  ones (nOf (Nl kI) w.length) ++ false ::
    (dp (nOf (Nl kI) w.length) w ++
      (f (tk (nOf (Nl kI) w.length) w) ++
        hV f (nOf (Nl kI) w.length) (tk (nOf (Nl kI) w.length) w) (dp (nOf (Nl kI) w.length) w)))

theorem len_hV (f : List Bool -> List Bool) (n : Nat) (x s : List Bool) (hx : x.length = n)
    (hs : (n + 1) * n <= s.length) : (hV f n x s).length = n + 1 := by
  have hl : (rT (kv f n x) x s).length = kv f n x := by
    refine len_rT_ge _ _ _ ?_
    rw [hx]
    exact Nat.le_trans (Nat.mul_le_mul_right n (kv_le f n x)) hs
  exact len_padTo (n + 1) _ (Nat.le_trans (Nat.le_of_eq hl) (kv_le f n x))

theorem hV_app (f : List Bool -> List Bool) (n : Nat) (x s s1 : List Bool) (hx : x.length = n)
    (hs : s.length = (n + 1) * n) : hV f n x (s ++ s1) = hV f n x s := by
  unfold hV
  rw [rT_app_le _ x s s1 (by rw [hx, hs]; exact Nat.mul_le_mul_right n (kv_le f n x))]

theorem Fvar_eq (f : List Bool -> List Bool) (n r1 : Nat) (x s s1 : List Bool)
    (hx : x.length = n) (hs : s.length = (n + 1) * n) (hs1 : s1.length = r1)
    (hn : nOf (Nl kI) (Nl kI n + r1) = n) :
    Fvar f (x ++ (s ++ s1)) = ones n ++ false :: ((s ++ s1) ++ (f x ++ hV f n x s)) := by
  have hnw : nOf (Nl kI) (x ++ (s ++ s1)).length = n := by
    rw [len_app, len_app, hx, hs, hs1]
    show nOf (Nl kI) (n + ((n + 1) * n + r1)) = n
    rw [← Nat.add_assoc]
    exact hn
  unfold Fvar
  rw [hnw, tk_app' n x _ hx, dp_app' n x _ hx, hV_app f n x s s1 hx hs]

/-- Decoding: equal outputs give the same seed, equal images and equal padded hashes. -/
theorem Fvar_dec (f : List Bool -> List Bool) (Lf : Nat -> Nat)
    (hlf : forall n x, x.length = n -> (f x).length = Lf n)
    (w w' : List Bool) (n r r' : Nat)
    (hw : w.length = n + r) (hw' : w'.length = n + r')
    (hn : nOf (Nl kI) w.length = n) (hn' : nOf (Nl kI) w'.length = n)
    (hr : (n + 1) * n <= r) (hr' : (n + 1) * n <= r')
    (he : Fvar f w' = Fvar f w) :
    dp n w' = dp n w /\ f (tk n w') = f (tk n w) /\
      hV f n (tk n w') (dp n w') = hV f n (tk n w) (dp n w) := by
  unfold Fvar at he
  rw [hn, hn'] at he
  have ⟨_, e2⟩ := ones_cancel n n _ _ he
  have hx := len_tk n r w hw
  have hx' := len_tk n r' w' hw'
  have hs := len_dp n r w hw
  have hs' := len_dp n r' w' hw'
  have hh := len_hV f n (tk n w) (dp n w) hx (by rw [hs]; exact hr)
  have hh' := len_hV f n (tk n w') (dp n w') hx' (by rw [hs']; exact hr')
  have hlen : (f (tk n w') ++ hV f n (tk n w') (dp n w')).length =
      (f (tk n w) ++ hV f n (tk n w) (dp n w)).length := by
    rw [len_app, len_app, hlf n _ hx', hlf n _ hx, hh, hh']
  have htot := congrArg List.length e2
  rw [len_app, len_app (dp n w), hlen] at htot
  have ⟨es, er⟩ := app_cancel _ _ _ _ (add_rcancel _ _ _ htot) e2
  have hfl : (f (tk n w')).length = (f (tk n w)).length := by rw [hlf n _ hx', hlf n _ hx]
  have ⟨ef, eh⟩ := app_cancel _ _ _ _ hfl er
  exact ⟨es, ef, eh⟩

/-- The success test with the padded hash. -/
def okVP (f : List Bool -> List Bool) (n : Nat) (s y v : List Bool) : Option (List Bool) -> Bool
  | none => false
  | some x' => beqL (f x') y && beqL (hV f n x' s) (padTo (n + 1) v)

theorem okVP_inv (f : List Bool -> List Bool) (n : Nat) (s v x : List Bool) (o : Option (List Bool)) :
    bv (okVP f n s (f x) v o) <= bv (invOut f x o) := by
  cases o with
  | none => exact Nat.le_refl 0
  | some x' =>
    show bv (beqL (f x') (f x) && beqL (hV f n x' s) (padTo (n + 1) v)) <= bv (beqL (f x') (f x))
    cases beqL (f x') (f x) with
    | false => exact Nat.le_refl 0
    | true => cases beqL (hV f n x' s) (padTo (n + 1) v) with
      | false => exact Nat.zero_le _
      | true => exact Nat.le_refl 1

/-- Piece 80 with the padded hash. -/
theorem var_strongP (M : OM) (encA : List Bool -> List Bool -> List Bool)
    (encSV : List Bool -> List Bool -> List Bool -> List Bool) (f : List Bool -> List Bool)
    (Lf : Nat -> Nat) (hlf : forall n x, x.length = n -> (f x).length = Lf n)
    (hw : StrongOWa M encA f) (hil : InvLaw M encA encSV) (A : M.Prog) (eA : PE) :
    Exists fun n0 => forall n, n0 <= n -> forall adv : List Bool,
      sumL (fun s => sumL (fun x => bv (okVP f n s (f x) (rT (kv f n x) x s)
          (M.run A (pe eA n) (encA adv (s ++ (f x ++ hV f n x s)))))) (allBits n))
          (allBits ((n + 1) * n)) * (pe eA n + 2) <=
        pow2 n * pow2 ((n + 1) * n) := by
  cases hil A eA with
  | intro A' h =>
    cases h with
    | intro eP hA' =>
      let e' : PE := .add eP (.mul (.c 6) (.mul (.add .x (.c 1)) (.mul (.add eA (.c 2)) (.add eA (.c 2)))))
      have hmono : forall n, pe eP n <= pe e' n := fun n => Nat.le_add_right _ _
      cases hw A' e' with
      | intro n0 hn0 =>
        refine Exists.intro n0 (fun n hn adv => ?_)
        let ok : List Bool -> List Bool -> List Bool -> Bool :=
          fun s y v => okVP f n s y v (M.run A (pe eA n) (encA adv (s ++ (y ++ padTo (n + 1) v))))
        have h1 := var_inv f n (Lf n) (hlf n) ok
        have hsv : forall s v, count (fun x => ok s (f x) v) (allBits n) * (pe e' n + 2) <= pow2 n := by
          intro s v
          refine Nat.le_trans (Nat.mul_le_mul_right _ ?_) (hn0 n hn (encSV s (padTo (n + 1) v) adv))
          rw [← sumL_bv, ← sumL_bv]
          refine sumL_mono _ _ _ (fun x _ => ?_)
          rw [hA' e' hmono n s (padTo (n + 1) v) adv (f x)]
          exact okVP_inv f n s v x _
        have hU : sumN (fun j => sumL (fun s => sumL (fun x => count (fun v => ok s (f x) (List.take (j + 1) v))
            (allBits (n + 1))) (allBits n)) (allBits ((n + 1) * n))) n * (pe e' n + 2) <=
            (n + 1) * (pow2 ((n + 1) * n) * (pow2 (n + 1) * pow2 n)) := by
          refine sumN_le_mul _ _ _ n (fun j _ => ?_)
          refine Nat.le_trans (sumL_le_mul _ _ (pow2 (n + 1) * pow2 n) _ (fun s _ => ?_)) ?_
          · rw [sumL_congr _ _ (fun x => (sumL_bv _ _).symm),
              sumL_swap (fun x v => bv (ok s (f x) (List.take (j + 1) v))) (allBits (n + 1)) (allBits n)]
            refine Nat.le_trans (sumL_le_mul _ _ (pow2 n) _ (fun v _ => ?_)) ?_
            · rw [sumL_bv]
              exact hsv s (List.take (j + 1) v)
            · rw [Found.Owf8.len_allBits]
              exact Nat.le_refl _
          · rw [Found.Owf8.len_allBits]
            exact Nat.le_refl _
        have hE : 6 * (n + 1) * ((pe eA n + 2) * (pe eA n + 2)) <= pe e' n + 2 := by
          show 6 * (n + 1) * ((pe eA n + 2) * (pe eA n + 2)) <=
            pe eP n + 6 * ((n + 1) * ((pe eA n + 2) * (pe eA n + 2))) + 2
          rw [Found.Owf10.mul_assoc' 6 (n + 1)]
          exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
        exact var_fin _ _ (pow2 (n + 1)) (pe e' n + 2) (pow2 n) (pow2 ((n + 1) * n)) (pe eA n + 2) n
          (Found.Owf1.pow2_pos (n + 1)) h1 hU hE

/-- One input: inverting Fvar on x s0 s1 inverts F_n on (s0, x). -/
theorem pt_boundV (f : List Bool -> List Bool) (Lf : Nat -> Nat)
    (hlf : forall n x, x.length = n -> (f x).length = Lf n)
    (n r1 : Nat) (x s0 s1 : List Bool) (hx : x.length = n) (hs0 : s0.length = (n + 1) * n)
    (hs1 : s1.length = r1) (hn : nOf (Nl kI) (Nl kI n + r1) = n) (o : Option (List Bool)) :
    bv (invOut (Fvar f) (x ++ (s0 ++ s1)) o) <=
      bv (okVP f n s0 (f x) (rT (kv f n x) x s0) (Option.map (tk n) o)) := by
  cases o with
  | none => exact Nat.le_refl 0
  | some w' =>
    show bv (beqL (Fvar f w') (Fvar f (x ++ (s0 ++ s1)))) <=
      bv (beqL (f (tk n w')) (f x) && beqL (hV f n (tk n w') s0) (padTo (n + 1) (rT (kv f n x) x s0)))
    cases e : beqL (Fvar f w') (Fvar f (x ++ (s0 ++ s1))) with
    | false => exact Nat.zero_le _
    | true =>
      have he := Found.Owf2.beqL_eq _ _ e
      have hw : (x ++ (s0 ++ s1)).length = n + ((n + 1) * n + r1) := by
        rw [len_app, len_app, hx, hs0, hs1]
      have hNw : (x ++ (s0 ++ s1)).length = Nl kI n + r1 := by
        rw [hw]
        show n + ((n + 1) * n + r1) = n + (n + 1) * n + r1
        exact (Nat.add_assoc _ _ _).symm
      have hnw : nOf (Nl kI) (x ++ (s0 ++ s1)).length = n := by rw [hNw]; exact hn
      have hnw' : nOf (Nl kI) w'.length = n := by
        have he2 := he
        unfold Fvar at he2
        rw [hnw] at he2
        exact (ones_cancel _ _ _ _ he2).1
      have hle := nOf_le (Nl kI) w'.length (Nat.zero_le _)
      rw [hnw'] at hle
      have ⟨r', hr'⟩ := Found.Owf10.exists_add _ _ hle
      have hw' : w'.length = n + ((n + 1) * n + r') := by
        rw [← hr']
        exact Nat.add_assoc _ _ _
      have ⟨es, ef, eh⟩ := Fvar_dec f Lf hlf (x ++ (s0 ++ s1)) w' n _ _ hw hw' hnw hnw'
        (Nat.le_add_right _ _) (Nat.le_add_right _ _) he
      rw [tk_app' n x _ hx] at ef
      rw [dp_app' n x _ hx] at es
      rw [tk_app' n x _ hx, dp_app' n x _ hx, es] at eh
      have htk' : (tk n w').length = n := Found.Owf37.len_tk n _ w' hw'
      rw [hV_app f n (tk n w') s0 s1 htk' hs0, hV_app f n x s0 s1 hx hs0] at eh
      rw [ef, Found.Owf2.beqL_refl]
      show 1 <= bv (beqL (hV f n (tk n w') s0) (hV f n x s0))
      rw [eh, Found.Owf2.beqL_refl]
      exact Nat.le_refl 1

/-- A strong one-way function gives the strong one-way function Fvar on every length. -/
theorem var_strong_all (M : OM) (encA : List Bool -> List Bool -> List Bool)
    (encSV : List Bool -> List Bool -> List Bool -> List Bool) (encR : List Bool -> List Bool -> List Bool)
    (f : List Bool -> List Bool) (Lf : Nat -> Nat) (hlf : forall n x, x.length = n -> (f x).length = Lf n)
    (hw : StrongOWa M encA f) (hil : InvLaw M encA encSV) (hrl : RegLaw M encA encR kI) :
    StrongOWa M encA (Fvar f) := by
  intro A eA
  cases hrl A eA with
  | intro A' h =>
    cases h with
    | intro eP hA' =>
      let e2 : PE := .add eP (comp eA NlB)
      have hmono : forall n, pe eP n <= pe e2 n := fun n => Nat.le_add_right _ _
      cases var_strongP M encA encSV f Lf hlf hw hil A' e2 with
      | intro n0 hn0 =>
        refine Exists.intro (Nl kI n0 + n0 + Nl kI 0) (fun N hN adv => ?_)
        have h0 : Nl kI 0 <= N := Nat.le_trans (Nat.le_add_left _ _) hN
        have hN1 : Nl kI n0 <= N := Nat.le_trans (Nat.le_trans (Nat.le_add_right _ n0) (Nat.le_add_right _ _)) hN
        have hN2 : n0 <= N := Nat.le_trans (Nat.le_trans (Nat.le_add_left n0 _) (Nat.le_add_right _ _)) hN
        have hge := nOf_ge (Nl kI) N n0 hN1 hN2
        have hle := nOf_le (Nl kI) N h0
        have hmax := nOf_max (Nl kI) (Nl_ge kI) N
        generalize hn : nOf (Nl kI) N = n at hge hle hmax
        have ⟨r1, hr1⟩ := Found.Owf10.exists_add _ _ hle
        subst hr1
        have hE : pe eA (Nl kI n + r1) + 2 <= pe e2 n + 2 := by
          refine Nat.add_le_add_right ?_ 2
          show pe eA (Nl kI n + r1) <= pe eP n + pe (comp eA NlB) n
          rw [pe_comp]
          exact Nat.le_trans (pe_mono _ _ (Nat.le_trans (Nat.le_of_lt hmax)
            (Nl_bound kI (fun m => Nat.le_refl m) n)) eA) (Nat.le_add_left _ _)
        have hs1 : forall s1, InL s1 (allBits r1) ->
            sumL (fun s => sumL (fun x => bv (invOut (Fvar f) (x ++ (s ++ s1))
                (M.run A (pe eA (Nl kI n + r1)) (encA adv (Fvar f (x ++ (s ++ s1))))))) (allBits n))
                (allBits ((n + 1) * n)) * (pe eA (Nl kI n + r1) + 2) <= pow2 n * pow2 ((n + 1) * n) := by
          intro s1 hm
          have hl1 := allBits_len r1 s1 hm
          refine Nat.le_trans (Nat.mul_le_mul ?_ hE) (hn0 n hge (encR s1 adv))
          refine sumL_mono _ _ _ (fun s hsm => ?_)
          refine sumL_mono _ _ _ (fun x hxm => ?_)
          have hx := allBits_len n x hxm
          have hs := allBits_len ((n + 1) * n) s hsm
          have hz := hA' e2 hmono n s1 adv (s ++ (f x ++ hV f n x s))
          rw [tk_app' _ s _ hs, dp_app' _ s _ hs, hl1] at hz
          rw [← Fvar_eq f n r1 x s s1 hx hs hl1 hn] at hz
          rw [hz]
          exact pt_boundV f Lf hlf n r1 x s s1 hx hs hl1 hn _
        show count (fun w => invOut (Fvar f) w (M.run A (pe eA (Nl kI n + r1)) (encA adv (Fvar f w))))
            (allBits (n + (n + 1) * n + r1)) * (pe eA (Nl kI n + r1) + 2) <= pow2 (n + (n + 1) * n + r1)
        rw [Found.Owf60.split3 _ n ((n + 1) * n) r1, ← sumL_mulR]
        refine Nat.le_trans (sumL_mono _ (fun _ => pow2 n * pow2 ((n + 1) * n)) _ hs1) (Nat.le_of_eq ?_)
        rw [Found.Owf20.sumL_const_eq, Found.Owf6.count_const]
        show 1 * pow2 r1 * (pow2 n * pow2 ((n + 1) * n)) = pow2 (n + (n + 1) * n + r1)
        rw [Nat.one_mul]
        rw [Found.Owf5.pow2_add, Found.Owf5.pow2_add]
        exact Nat.mul_comm _ _

end Found.Owf81

#print axioms Found.Owf81.len_padTo
#print axioms Found.Owf81.padTo_inj
#print axioms Found.Owf81.beqL_pad
#print axioms Found.Owf81.rT_app_le
#print axioms Found.Owf81.len_hV
#print axioms Found.Owf81.hV_app
#print axioms Found.Owf81.Fvar_eq
#print axioms Found.Owf81.Fvar_dec
#print axioms Found.Owf81.okVP_inv
#print axioms Found.Owf81.var_strongP
#print axioms Found.Owf81.pt_boundV
#print axioms Found.Owf81.var_strong_all
