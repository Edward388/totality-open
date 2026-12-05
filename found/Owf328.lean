/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 328. found/Owf328 -- Yao's amplification with the search law on inputs of length n
  (T332L, weak to strong, 11; YaoLawB in RMN, Y5).

  The proof of Yao's amplification uses the search law only for the x of length n whose images
  it inverts.  A search program with a polynomial budget cannot read f x for an x of any length,
  so the law is asked only for x of length n.
    * coreN: Owf18.core with the law for x of length n;
    * YaoLawN, yaoN: WeakOWa and YaoLawN give StrongDP.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf327

namespace Found.Owf328

open Found.Pnp3 (OM PE pe)
open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (beqL count invOut)
open Found.Owf2 (count_mono beqL_eq)
open Found.Owf3 (add_mul')
open Found.Owf8 (sumL count_split)
open Found.Owf10 (mul_comm' mul_assoc' mul_cancel_le)
open Found.Owf12 (mul_pow' pow_le_base miss_pow swap4)
open Found.Owf13 (Fimg allB count_blocks take_app_le)
open Found.Owf14 (splits mem_splits blk allB_false take_all' drop_len posCnt goodAt good anyP yao_count)
open Found.Owf15 (extract len_take_le)
open Found.Owf16 (miss advice_exists pow2_mulT)
open Found.Owf18
open Found.Owf322 (buildS TlShape)

def YaoLawN (M : OM) (encA : List Bool -> List Bool -> List Bool) (f : List Bool -> List Bool) (q : PE) : Prop :=
  forall (B : M.Prog) (e : PE), Exists fun A : M.Prog => Exists fun eA : PE =>
    forall (n : Nat) (advB : List Bool) (tl : List ((Nat × Nat) × List Bool)),
      TlShape n (mlen q n) (yT q e n) tl -> Exists fun advA : List Bool =>
      forall x, x.length = n -> Hit M encA f B e n (mlen q n) (yT q e n) advB tl x ->
        invOut f x (M.run A (pe eA n) (encA advA (f x))) = true

theorem coreN (M : OM) (encA : List Bool -> List Bool -> List Bool) (f : List Bool -> List Bool) (lf : Nat -> Nat)
    (hf : forall u, (f u).length = lf u.length) (B : M.Prog) (e : PE) (A : M.Prog) (eA : PE)
    (n m T K : Nat) (advB advA : List Bool) (tl : List ((Nat × Nat) × List Bool))
    (htl : forall p, p ∈ splits m -> Exists fun adv => (p, adv) ∈ tl /\ forall x, x.length = n ->
      goodAt (succS M encA f B e n m advB) n K x p = true ->
        miss (n * p.1 + n * p.2) T (hitH M encA f B e n m advB p.1 p.2 x) adv = false)
    (hlaw : forall x, x.length = n -> Hit M encA f B e n m T advB tl x ->
      invOut f x (M.run A (pe eA n) (encA advA (f x))) = true) :
    forall x, x.length = n -> good (succS M encA f B e n m advB) n K m x = true ->
      invOut f x (M.run A (pe eA n) (encA advA (f x))) = true := by
  intro x hx hg
  cases anyP_true _ _ hg with
  | intro p hp =>
    cases htl p hp.1 with
    | intro adv hadv =>
      have hmiss := hadv.2 x hx hp.2
      cases allB_false (n * p.1 + n * p.2) _ T adv hmiss with
      | intro k hk =>
        have hH : hitH M encA f B e n m advB p.1 p.2 x (blk (n * p.1 + n * p.2) k.1 adv) = true := by
          have t := hk.2
          cases eh : hitH M encA f B e n m advB p.1 p.2 x (blk (n * p.1 + n * p.2) k.1 adv) with
          | true => rfl
          | false =>
            rw [eh] at t
            exact Bool.noConfusion t
        apply hlaw x hx
        refine Exists.intro p (Exists.intro adv (And.intro hadv.1 (And.intro hp.1 (Exists.intro k (And.intro hk.1 ?_)))))
        generalize hu : blk (n * p.1 + n * p.2) k.1 adv = u at hH
        have hl : u.length = n * p.1 + n * p.2 := Nat.eq_of_beq_eq_true (Found.Owf2.and_left hH)
        have hS := Found.Owf2.and_right hH
        generalize hr' : List.take (n * p.1) u = r at hS
        generalize hw' : List.drop (n * p.1) u = w at hS
        have hr : r.length = n * p.1 := by
          rw [← hr']
          exact len_take_le _ u (by rw [hl]; exact Nat.le_add_right _ _)
        have hm : m = p.1 + (1 + p.2) := by
          rw [← Nat.add_assoc]
          exact (mem_splits m p hp.1).symm
        have hS' : okT n m f (r ++ (x ++ w)) (M.run B (pe e n) (encA advB (Fimg n f m (r ++ (x ++ w))))) = true := hS
        cases er : M.run B (pe e n) (encA advB (Fimg n f m (r ++ (x ++ w)))) with
        | none =>
          rw [er] at hS'
          exact Bool.noConfusion hS'
        | some z =>
          rw [er] at hS'
          have hz0 : z.length = n * m := Nat.eq_of_beq_eq_true (Found.Owf2.and_left hS')
          have he0 : Fimg n f m z = Fimg n f m (r ++ (x ++ w)) := beqL_eq _ _ (Found.Owf2.and_right hS')
          have hz : z.length = n * (p.1 + (1 + p.2)) := by rw [← hm]; exact hz0
          have he : Fimg n f (p.1 + (1 + p.2)) z = Fimg n f (p.1 + (1 + p.2)) (r ++ (x ++ w)) := by
            rw [← hm]; exact he0
          have hfn : forall u, u.length = n -> (f u).length = lf n := fun u hu => by rw [hf u, hu]
          refine Exists.intro z (And.intro ?_ (extract n (lf n) f hfn p.1 p.2 r x w z hr hx hz he))
          rw [← fimg3 n p.1 p.2 f r x w hr hx, ← hm]
          exact er

/-- A weak bound on the good points gives a bound on the tuples of good points. -/

theorem yaoN (M : OM) (encA : List Bool -> List Bool -> List Bool) (f : List Bool -> List Bool) (q : PE)
    (lf : Nat -> Nat) (hf : forall u, (f u).length = lf u.length)
    (hw : WeakOWa M encA f q) (hlaw : YaoLawN M encA f q) : StrongDP M encA f q := by
  intro B e
  cases hlaw B e with
  | intro A hA =>
    cases hA with
    | intro eA hA =>
      cases hw A eA with
      | intro n1 hn1 =>
        cases Found.Owf17.eventually_pow2 (.add (.add (.add e (.c 2)) (.add e (.c 2))) (.c 1)) with
        | intro n2 hn2 =>
          refine Exists.intro (n1 + n2 + 1) (fun n hn advB => ?_)
          have hn1' : n1 <= n := Nat.le_trans (Nat.le_trans (Nat.le_add_right n1 n2) (Nat.le_succ _)) hn
          have hn2' : n2 <= n := Nat.le_trans (Nat.le_trans (Nat.le_add_left n2 n1) (Nat.le_succ _)) hn
          have hn0 : 1 <= n := Nat.le_trans (Nat.le_add_left 1 (n1 + n2)) hn
          have hN : (pe e n + 2) + (pe e n + 2) + 1 <= pow2 n := hn2 n hn2'
          have hm : 1 <= mlen q n := Nat.mul_le_mul (Nat.succ_pos (pe q n)) hn0
          let m := mlen q n
          let E := pe e n + 2
          let K := m * (E + E) + 1
          let S := succS M encA f B e n m advB
          have hadv : forall p, p ∈ splits m -> Exists fun adv => adv.length = (n * p.1 + n * p.2) * yT q e n /\
              forall x, x.length = n -> goodAt S n K x p = true ->
                miss (n * p.1 + n * p.2) (yT q e n) (hitH M encA f B e n m advB p.1 p.2 x) adv = false :=
            fun p _ => advice_exists (n * p.1 + n * p.2) (m * (E + E)) n (hitH M encA f B e n m advB p.1 p.2)
              (fun x => goodAt S n K x p) (fun x hg => by
                rw [cnt_hit M encA f B e n m advB p.1 p.2 x]
                exact le_of_ble hg)
          cases buildS (fun p adv => forall x, x.length = n -> goodAt S n K x p = true ->
              miss (n * p.1 + n * p.2) (yT q e n) (hitH M encA f B e n m advB p.1 p.2 x) adv = false)
              (fun p => (n * p.1 + n * p.2) * yT q e n) (splits m) hadv with
          | intro tl htl0 =>
            have htl := htl0.2.2
            cases hA n advB tl (And.intro htl0.1 htl0.2.1) with
            | intro advA hinv =>
              have hall := coreN M encA f lf hf B e A eA n m (yT q e n) K advB advA tl htl hinv
              have hcg : count (good S n K m) (allBits n) * (pe q n + 1) <= pow2 n * pe q n :=
                Nat.le_trans (Nat.mul_le_mul_right _ (count_mono_len n _ _ hall)) (hn1 n hn1' advA)
              have hG : count (good S n K m) (allBits n) ^ m * pow2 n <= pow2 (n * m) := by
                rw [pow2_mulT n m]
                exact pow_bound _ (pe q n) n hcg
              have hs := yao_count S n K m
              rw [count_blocks n (good S n K m) m] at hs
              exact yao_arith _ _ _ m E (pow2 n) hm hN hG hs

end Found.Owf328

#print axioms Found.Owf328.coreN
#print axioms Found.Owf328.yaoN
