/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 87. found/Owf87 -- the localized Goldreich--Levin theorem: hardness of inversion on
  a part sigma of the inputs gives unpredictability of <x, r> on that part, in absolute form:
      sum_{x in sigma} #{r : P(f x, r) = <x, r>} * 2E <= |sigma| * 2^n * E + 2 * 2^n * 2^n,
  i.e. the predictor's total advantage over 1/2 on sigma is at most 2^n * 2^n / E.  With sigma
  everything this is exactly HardCore of piece 27.  (Needed for the general generator: the bit is
  pseudorandom only on the blocks whose guessed layer index equals the true one.)

    * StrongOn: every advice inverter inverts at most a 1/(e+2) share of all inputs inside sigma;
    * HardOn: the bound above for every advice predictor, for large n;
    * pt_loc: the bound for one input; gl_loc: StrongOn and GLLaw give HardOn;
    * hard_all: HardOn with sigma = everything is HardCore.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf86

namespace Found.Owf87

open Found.Pnp3 (OM PE pe)
open Found.Pnp8 (allBits InL allBits_complete)
open Found.Pnp9 (pow2)
open Found.Owf1 (count invOut)
open Found.Owf2 (bv)
open Found.Owf8 (sumL len_allBits)
open Found.Owf9 (sumL_mono sumL_mulR sumL_add)
open Found.Owf10 (sumL_bv mul_comm' mul_assoc')
open Found.Owf14 (blk allB_false)
open Found.Owf16 (advice_exists)
open Found.Owf24 (sel)
open Found.Owf25 (cand gst len_gst decode)
open Found.Owf26 (corrX badI anyN anyN_false seeds_half)
open Found.Owf27 (predX HardCore GLLaw glK exists_l count_sel)

def StrongOn (M : OM) (encA : List Bool -> List Bool -> List Bool) (f : List Bool -> List Bool)
    (sg : Nat -> List Bool -> Bool) : Prop :=
  forall (A : M.Prog) (eA : PE), Exists fun n0 => forall n, n0 <= n -> forall adv : List Bool,
    count (fun x => sg n x && invOut f x (M.run A (pe eA n) (encA adv (f x)))) (allBits n) * (pe eA n + 2) <=
      pow2 n

def HardOn (M : OM) (encA : List Bool -> List Bool -> List Bool) (f : List Bool -> List Bool)
    (sg : Nat -> List Bool -> Bool) : Prop :=
  forall (P : M.Prog) (e : PE), Exists fun n0 => forall n, n0 <= n -> forall advP : List Bool,
    sumL (fun x => bv (sg n x) * corrX n (predX M encA f P e n advP x) x) (allBits n) *
        ((pe e n + 2) + (pe e n + 2)) <=
      count (sg n) (allBits n) * (pow2 n * (pe e n + 2)) + pow2 n * pow2 n * 2

/-- One input: inside sigma, either the input is good (counted separately) or the advantage is small. -/
theorem pt_loc (q E C : Nat) (s : Bool) (hC : C <= q) :
    bv s * C * (E + E) <=
      bv s * (q * E + q) + bv (s && Nat.ble (q * (E + 1)) (C * (E + E))) * (q * E) := by
  cases s with
  | false =>
    show 0 * C * (E + E) <= _
    rw [Nat.zero_mul, Nat.zero_mul]
    exact Nat.zero_le _
  | true =>
    show 1 * C * (E + E) <= 1 * (q * E + q) + bv (Nat.ble (q * (E + 1)) (C * (E + E))) * (q * E)
    rw [Nat.one_mul, Nat.one_mul]
    cases eb : Nat.ble (q * (E + 1)) (C * (E + E)) with
    | true =>
      show C * (E + E) <= q * E + q + 1 * (q * E)
      rw [Nat.one_mul]
      refine Nat.le_trans (Nat.mul_le_mul_right _ hC) ?_
      rw [Nat.mul_add, Nat.add_right_comm]
      exact Nat.le_add_right _ _
    | false =>
      show C * (E + E) <= q * E + q + 0 * (q * E)
      rw [Nat.zero_mul, Nat.add_zero, ← Nat.mul_succ]
      refine Nat.le_of_lt (Nat.lt_of_not_le (fun hle => ?_))
      have t : Nat.ble (q * (E + 1)) (C * (E + E)) = true := Nat.ble_eq_true_of_le hle
      rw [eb] at t
      exact Bool.noConfusion t

/-- The localized Goldreich--Levin theorem. -/
theorem gl_loc (M : OM) (encA : List Bool -> List Bool -> List Bool) (f : List Bool -> List Bool)
    (sg : Nat -> List Bool -> Bool) (hw : StrongOn M encA f sg) (hlaw : GLLaw M encA f) :
    HardOn M encA f sg := by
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
        have hE : 1 <= E := Nat.le_add_left 1 (pe e n + 1)
        let good : List Bool -> Bool := fun x => sg n x && Nat.ble (q * (E + 1)) (corrX n (Px x) x * (E + E))
        let G := count good (allBits n)
        -- the per-input bound, summed
        have hsum : sumL (fun x => bv (sg n x) * corrX n (Px x) x) (allBits n) * (E + E) <=
            count (sg n) (allBits n) * (q * E + q) + G * (q * E) := by
          rw [← sumL_mulR]
          refine Nat.le_trans (sumL_mono _ (fun x => bv (sg n x) * (q * E + q) + bv (good x) * (q * E))
            (allBits n) (fun x _ => pt_loc q E (corrX n (Px x) x) (sg n x) (Found.Owf5.count_le_pow _ n))) ?_
          rw [sumL_add, sumL_mulR (fun x => bv (sg n x)), sumL_mulR (fun x => bv (good x)), sumL_bv, sumL_bv]
          exact Nat.le_refl _
        -- every good input is inverted
        cases exists_l (glK e n) (Nat.le_add_left 1 _) with
        | intro l hl =>
          have hM : n * (E * E) * 2 <= count (fun _ => true) (sel l) := by
            have t := Nat.le_trans hl.1 (Nat.le_of_eq (count_sel l).symm)
            exact Nat.le_of_succ_le_succ t
          let H : List Bool -> List Bool -> Bool := fun x s =>
            Nat.beq s.length (n * l) && !(anyN (fun i => badI n (Px x) x l i s) n)
          have hgood : forall x, good x = true -> pow2 (n * l) <= (1 + 1) * count (H x) (allBits (n * l)) := by
            intro x hgx
            have hcx : pow2 n * (E + 1) <= corrX n (Px x) x * (E + E) :=
              Nat.le_of_ble_eq_true (Found.Owf2.and_right hgx)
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
                  (sg n x && invOut f x (M.run A (pe eA n) (encA advA (f x)))) = true := by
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
                  have hiv := hinv x (Exists.intro k (And.intro hk.1 (Exists.intro _ (And.intro hgm (by
                    show f (cand n (Px x) l (blk (n * l) k.1 seeds) (gst n x l (blk (n * l) k.1 seeds))) = f x
                    rw [hdec])))))
                  rw [Found.Owf2.and_left hgx]
                  exact hiv
              have hcnt := Found.Owf18.count_mono_len n good _ hall
              have hbound := hn1 n hn advA
              have hGE : G * E <= q := by
                have hEA : E <= pe eA n + 2 := Nat.add_le_add_right (Nat.le_of_succ_le (hA.1 n)) 2
                exact Nat.le_trans (Nat.mul_le_mul_left G hEA)
                  (Nat.le_trans (Nat.mul_le_mul_right _ hcnt) hbound)
              have hSq : count (sg n) (allBits n) * q <= q * q :=
                Nat.mul_le_mul_right q (Found.Owf5.count_le_pow _ n)
              show sumL (fun x => bv (sg n x) * corrX n (Px x) x) (allBits n) * (E + E) <=
                count (sg n) (allBits n) * (q * E) + q * q * 2
              refine Nat.le_trans hsum ?_
              have e1 : G * (q * E) = q * (G * E) := by
                rw [← mul_assoc', mul_comm' G q, mul_assoc']
              rw [e1, Nat.mul_add, Nat.add_assoc, Nat.mul_two]
              exact Nat.add_le_add_left (Nat.add_le_add hSq (Nat.mul_le_mul_left q hGE)) _

/-- With sigma = everything, HardOn is HardCore. -/
theorem hard_all (M : OM) (encA : List Bool -> List Bool -> List Bool) (f : List Bool -> List Bool)
    (h : HardOn M encA f (fun _ _ => true)) : HardCore M encA f := by
  intro P e
  cases h P e with
  | intro n0 hn0 =>
    refine Exists.intro n0 (fun n hn advP => ?_)
    have t := hn0 n hn advP
    have e1 : sumL (fun x => bv true * corrX n (predX M encA f P e n advP x) x) (allBits n) =
        sumL (fun x => corrX n (predX M encA f P e n advP x) x) (allBits n) :=
      Found.Owf10.sumL_congr _ _ (fun x => Nat.one_mul _) _
    have e2 : count (fun _ => true) (allBits n) = pow2 n := len_allBits n
    rw [e1, e2] at t
    refine Nat.le_trans t (Nat.le_of_eq ?_)
    generalize pe e n + 2 = X
    generalize pow2 n = q
    lib_nat

end Found.Owf87

#print axioms Found.Owf87.pt_loc
#print axioms Found.Owf87.gl_loc
#print axioms Found.Owf87.hard_all
