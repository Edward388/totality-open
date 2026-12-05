/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 27. found/Owf27 -- the Goldreich--Levin theorem (advice version): the inner
  product bit <x, r> is hard-core for every strong one-way function.

    * predBit, predX: the predictor's bit on (f x, r);
    * HardCore: every advice predictor guesses <x, r> on at most a 1/2 + 1/E share of the pairs
      (x, r), E = e(n) + 2, for large n;
    * StrongOWa: every advice inverter succeeds on at most a 1/(e+2) share, for large n;
    * GLLaw: the decoder A (try every seed of its advice and every guess, keep a candidate
      mapping to f x) exists, runs longer than the predictor, and uses l with 2^l <= 2 glK;
    * markov_ar: the good points are at least 2^n / E;
    * exists_l, cnt_zero, count_sel: the choice of l;
    * gl: StrongOWa and GLLaw give HardCore.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf26

namespace Found.Owf27

open Found.Pnp3 (OM PE pe)
open Found.Pnp8 (allBits mapC InL allBits_complete)
open Found.Pnp9 (pow2)
open Found.Owf1 (count invOut count_app count_mapC)
open Found.Owf2 (bv)
open Found.Owf3 (add_mul' add_cancel_le)
open Found.Owf7 (xb)
open Found.Owf8 (sumL len_allBits)
open Found.Owf9 (sumL_mono sumL_mulR sumL_add)
open Found.Owf10 (sumL_bv mul_comm' mul_assoc' mul_cancel_le)
open Found.Owf13 (allB)
open Found.Owf14 (splits blk allB_false)
open Found.Owf16 (miss advice_exists)
open Found.Owf19 (ip)
open Found.Owf20 (anyB)
open Found.Owf24 (sel count_filt_true)
open Found.Owf25 (cand gst len_gst decode)
open Found.Owf26 (corrX badI anyN anyN_false seeds_half)

def predBit : Option (List Bool) -> Bool
  | none => false
  | some [] => false
  | some (b :: _) => b

def predX (M : OM) (encA : List Bool -> List Bool -> List Bool) (f : List Bool -> List Bool) (P : M.Prog) (e : PE)
    (n : Nat) (advP x r : List Bool) : Bool :=
  predBit (M.run P (pe e n) (encA advP (f x ++ r)))

def HardCore (M : OM) (encA : List Bool -> List Bool -> List Bool) (f : List Bool -> List Bool) : Prop :=
  forall (P : M.Prog) (e : PE), Exists fun n0 => forall n, n0 <= n -> forall advP : List Bool,
    sumL (fun x => corrX n (predX M encA f P e n advP x) x) (allBits n) * ((pe e n + 2) + (pe e n + 2)) <=
      pow2 n * pow2 n * ((pe e n + 2) + 2)

def StrongOWa (M : OM) (encA : List Bool -> List Bool -> List Bool) (f : List Bool -> List Bool) : Prop :=
  forall (A : M.Prog) (eA : PE), Exists fun n0 => forall n, n0 <= n -> forall adv : List Bool,
    count (fun x => invOut f x (M.run A (pe eA n) (encA adv (f x)))) (allBits n) * (pe eA n + 2) <= pow2 n

def glK (e : PE) (n : Nat) : Nat := n * ((pe e n + 2) * (pe e n + 2)) * 2 + 1

def GLLaw (M : OM) (encA : List Bool -> List Bool -> List Bool) (f : List Bool -> List Bool) : Prop :=
  forall (P : M.Prog) (e : PE), Exists fun A : M.Prog => Exists fun eA : PE => (forall n, pe e n + 1 <= pe eA n) /\
    forall (n l : Nat) (advP seeds : List Bool), pow2 l <= glK e n + glK e n -> Exists fun advA : List Bool =>
      forall x, (Exists fun k : Nat × Nat => k ∈ splits ((1 + 1) * (n + 1)) /\ Exists fun g : List Bool =>
          InL g (allBits l) /\ f (cand n (predX M encA f P e n advP x) l (blk (n * l) k.1 seeds) g) = f x) ->
        invOut f x (M.run A (pe eA n) (encA advA (f x))) = true

theorem markov_ar (G Gc q E T : Nat) (hGc : Gc + G = q) (hq : 1 <= q)
    (hT : T <= G * (q * (E + E)) + Gc * (q * (E + 1))) (h : q * q * (E + 2) <= T) : q <= G * E := by
  have e0 : q * (E + 1) = q * E + q := Nat.mul_succ q E
  have e1 : q * q * (E + 2) = Gc * (q * (E + 1)) + (G * (q * E) + G * q) + q * q :=
    calc q * q * (E + 2) = q * (q * (E + 1)) + q * q := by rw [Nat.mul_succ (q * q) (E + 1), mul_assoc' q q (E + 1)]
      _ = (Gc + G) * (q * (E + 1)) + q * q := by rw [hGc]
      _ = Gc * (q * (E + 1)) + (G * (q * E) + G * q) + q * q := by
          rw [add_mul' Gc G, e0, Nat.mul_add G (q * E) q]
  have e2 : G * (q * (E + E)) = G * (q * E) + G * (q * E) := by rw [Nat.mul_add q E E, Nat.mul_add G]
  rw [e1] at h
  rw [e2] at hT
  have h1 := Nat.le_trans h hT
  rw [Nat.add_comm (G * (q * E) + G * (q * E)) (Gc * (q * (E + 1))), Nat.add_assoc] at h1
  have h2 := add_cancel_le _ _ _ h1
  rw [Nat.add_assoc] at h2
  have h3 := add_cancel_le _ _ _ h2
  have h4 : q * q <= q * (G * E) := by
    refine Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans h3 (Nat.le_of_eq ?_))
    rw [← mul_assoc', mul_comm' G q, mul_assoc']
  exact mul_cancel_le _ _ _ hq h4

theorem exists_l : forall K, 1 <= K -> Exists fun l => K <= pow2 l /\ pow2 l <= K + K
  | 0, h => absurd h (Nat.not_succ_le_zero 0)
  | K + 1, _ => by
    cases Nat.lt_or_ge K 1 with
    | inl h0 =>
      have hK : K = 0 := Nat.le_antisymm (Nat.le_of_lt_succ h0) (Nat.zero_le K)
      rw [hK]
      exact Exists.intro 0 (And.intro (Nat.le_refl 1) (Nat.le_succ 1))
    | inr h1 =>
      cases exists_l K h1 with
      | intro l hl =>
        cases Nat.lt_or_ge K (pow2 l) with
        | inl hlt =>
          refine Exists.intro l (And.intro hlt ?_)
          exact Nat.le_trans hl.2 (Nat.add_le_add (Nat.le_succ K) (Nat.le_succ K))
        | inr hge =>
          have he : pow2 l = K := Nat.le_antisymm hge hl.1
          refine Exists.intro (l + 1) (And.intro ?_ ?_)
          · show K + 1 <= pow2 l + pow2 l
            rw [he]
            exact Nat.add_le_add_left h1 K
          · show pow2 l + pow2 l <= K + 1 + (K + 1)
            rw [he]
            exact Nat.add_le_add (Nat.le_succ K) (Nat.le_succ K)

theorem cnt_zero : forall l, count (fun t => !(anyB t)) (allBits l) = 1
  | 0 => rfl
  | l + 1 => by
    show count (fun t => !(anyB t)) (mapC false (allBits l) ++ mapC true (allBits l)) = 1
    rw [count_app, count_mapC, count_mapC]
    show count (fun t => !(anyB t)) (allBits l) + count (fun _ => false) (allBits l) = 1
    rw [cnt_zero l, Found.Owf2.count_zero _ (fun _ => rfl)]

theorem count_sel (l : Nat) : count (fun _ => true) (sel l) + 1 = pow2 l := by
  show count (fun _ => true) (Found.Owf24.filt anyB (allBits l)) + 1 = pow2 l
  rw [count_filt_true, ← cnt_zero l, Nat.add_comm, Found.Owf16.count_not, len_allBits]

/-- The Goldreich--Levin theorem. -/
theorem gl (M : OM) (encA : List Bool -> List Bool -> List Bool) (f : List Bool -> List Bool)
    (hw : StrongOWa M encA f) (hlaw : GLLaw M encA f) : HardCore M encA f := by
  intro P e
  cases hlaw P e with
  | intro A hA =>
    cases hA with
    | intro eA hA =>
      cases hw A eA with
      | intro n1 hn1 =>
        refine Exists.intro n1 (fun n hn advP => ?_)
        let E := pe e n + 2
        let q := pow2 n
        let Px : List Bool -> List Bool -> Bool := predX M encA f P e n advP
        let T := sumL (fun x => corrX n (Px x) x) (allBits n)
        show T * (E + E) <= q * q * (E + 2)
        cases Nat.lt_or_ge (q * q * (E + 2)) (T * (E + E)) with
        | inr h => exact h
        | inl hlt =>
          exfalso
          have hq : 1 <= q := Found.Owf1.pow2_pos n
          have hE : 1 <= E := Nat.le_add_left 1 (pe e n + 1)
          let good : List Bool -> Bool := fun x => Nat.ble (q * (E + 1)) (corrX n (Px x) x * (E + E))
          let G := count good (allBits n)
          let Gc := count (fun x => !(good x)) (allBits n)
          have hGc : Gc + G = q := by
            show Gc + G = pow2 n
            rw [← len_allBits]
            exact Found.Owf16.count_not good (allBits n)
          have hT : T * (E + E) <= G * (q * (E + E)) + Gc * (q * (E + 1)) := by
            rw [← sumL_mulR]
            refine Nat.le_trans (sumL_mono _ (fun x => bv (good x) * (q * (E + E)) + bv (!(good x)) * (q * (E + 1)))
              (allBits n) (fun x _ => ?_)) ?_
            · cases eg : good x with
              | true =>
                show _ <= 1 * (q * (E + E)) + 0 * (q * (E + 1))
                rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
                exact Nat.mul_le_mul_right _ (Found.Owf5.count_le_pow _ n)
              | false =>
                show _ <= 0 * (q * (E + E)) + 1 * (q * (E + 1))
                rw [Nat.zero_mul, Nat.zero_add, Nat.one_mul]
                refine Nat.le_of_lt (Nat.lt_of_not_le (fun hle => ?_))
                have t := Nat.ble_eq_true_of_le hle
                have t' : good x = true := t
                rw [eg] at t'
                exact Bool.noConfusion t'
            · rw [sumL_add, sumL_mulR (fun x => bv (good x)), sumL_mulR (fun x => bv (!(good x))), sumL_bv, sumL_bv]
              exact Nat.le_refl _
          have hG : q <= G * E := markov_ar G Gc q E (T * (E + E)) hGc hq hT (Nat.le_of_lt hlt)
          -- the choice of l
          cases exists_l (glK e n) (Nat.le_add_left 1 _) with
          | intro l hl =>
            have hM : n * (E * E) * 2 <= count (fun _ => true) (sel l) := by
              have t := Nat.le_trans hl.1 (Nat.le_of_eq (count_sel l).symm)
              exact Nat.le_of_succ_le_succ t
            let H : List Bool -> List Bool -> Bool := fun x s =>
              Nat.beq s.length (n * l) && !(anyN (fun i => badI n (Px x) x l i s) n)
            have hgood : forall x, good x = true -> pow2 (n * l) <= (1 + 1) * count (H x) (allBits (n * l)) := by
              intro x hgx
              have hcx : pow2 n * (E + 1) <= corrX n (Px x) x * (E + E) := Nat.le_of_ble_eq_true hgx
              rw [Found.Owf3.count_ext_len (n * l) (H x) (fun s => !(anyN (fun i => badI n (Px x) x l i s) n))
                (fun s hs => by
                  show (Nat.beq s.length (n * l) && _) = _
                  rw [hs, Found.Owf18.beq_self]
                  rfl)]
              exact seeds_half n (Px x) x l E hE hcx hM
            cases advice_exists (n * l) 1 n H good hgood with
            | intro seeds hseeds =>
              cases hA.2 n l advP seeds hl.2 with
              | intro advA hinv =>
                have hall : forall x, x.length = n -> good x = true ->
                    invOut f x (M.run A (pe eA n) (encA advA (f x))) = true := by
                  intro x hx hgx
                  have hmiss := hseeds.2 x hx hgx
                  cases allB_false (n * l) _ ((1 + 1) * (n + 1)) seeds hmiss with
                  | intro k hk =>
                    have hH : H x (blk (n * l) k.1 seeds) = true := by
                      have t := hk.2
                      cases eh : H x (blk (n * l) k.1 seeds) with
                      | true => rfl
                      | false =>
                        rw [eh] at t
                        exact Bool.noConfusion t
                    have hs : (blk (n * l) k.1 seeds).length = n * l :=
                      Nat.eq_of_beq_eq_true (Found.Owf2.and_left hH)
                    have hany : anyN (fun i => badI n (Px x) x l i (blk (n * l) k.1 seeds)) n = false := by
                      have t := Found.Owf2.and_right hH
                      cases ea : anyN (fun i => badI n (Px x) x l i (blk (n * l) k.1 seeds)) n with
                      | false => rfl
                      | true =>
                        rw [ea] at t
                        exact Bool.noConfusion t
                    have hdec := decode n (Px x) x hx l (blk (n * l) k.1 seeds) hs
                      (fun i hi => anyN_false _ n hany i hi)
                    have hgm : InL (gst n x l (blk (n * l) k.1 seeds)) (allBits l) := by
                      have t := allBits_complete (gst n x l (blk (n * l) k.1 seeds))
                      rw [len_gst] at t
                      exact t
                    refine hinv x (Exists.intro k (And.intro hk.1 (Exists.intro _ (And.intro hgm ?_))))
                    show f (cand n (Px x) l (blk (n * l) k.1 seeds) (gst n x l (blk (n * l) k.1 seeds))) = f x
                    rw [hdec]
                have hcnt := Found.Owf18.count_mono_len n good _ hall
                have hbound := hn1 n hn advA
                -- G (eA + 2) <= q but G E >= q and eA + 2 >= E + 1
                have hG1 : 1 <= G := by
                  cases Nat.lt_or_ge G 1 with
                  | inr h1 => exact h1
                  | inl h0 =>
                    have hG0 : G = 0 := Nat.le_antisymm (Nat.le_of_lt_succ h0) (Nat.zero_le G)
                    rw [hG0, Nat.zero_mul] at hG
                    exact absurd (Nat.le_trans hq hG) (Nat.not_succ_le_zero 0)
                have hEA : E + 1 <= pe eA n + 2 := Nat.add_le_add_right (hA.1 n) 2
                have hfin : q + 1 <= q := by
                  refine Nat.le_trans ?_ (Nat.le_trans (Nat.mul_le_mul_right _ hcnt) hbound)
                  refine Nat.le_trans ?_ (Nat.mul_le_mul_left G hEA)
                  rw [Nat.mul_succ]
                  exact Nat.add_le_add hG hG1
                exact Nat.not_succ_le_self q hfin

end Found.Owf27

#print axioms Found.Owf27.markov_ar
#print axioms Found.Owf27.exists_l
#print axioms Found.Owf27.cnt_zero
#print axioms Found.Owf27.count_sel
#print axioms Found.Owf27.gl
