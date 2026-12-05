/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 322. found/Owf322 -- Yao's amplification with a bounded advice list
  (T332L, weak to strong, 5).

  Owf18.YaoLaw asks for one inverter A that works for every advice list tl; a program with a
  polynomial budget cannot read a long list.  The proof of Owf18.yao only uses lists built by
  Owf18.build over splits m, one entry per position with advice of length (n p1 + n p2) yT.
    * buildS: build that also records the shape (first components = the given list, advice
      lengths as prescribed);
    * TlShape, YaoLawB: the law only for lists of that shape;
    * yaoB: WeakOWa and YaoLawB give StrongDP (the proof of Owf18.yao with buildS).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf321

namespace Found.Owf322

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
open Found.Owf18 (mlen yT WeakOWa succS StrongDP Hit hitH core pow_bound yao_arith cnt_hit le_of_ble count_mono_len)

theorem buildS (P : Nat × Nat -> List Bool -> Prop) (len : Nat × Nat -> Nat) : forall l : List (Nat × Nat),
    (forall p, p ∈ l -> Exists fun adv => adv.length = len p /\ P p adv) ->
    Exists fun tl : List ((Nat × Nat) × List Bool) =>
      tl.map Prod.fst = l /\ (forall p adv, (p, adv) ∈ tl -> adv.length = len p) /\
      (forall p, p ∈ l -> Exists fun adv => (p, adv) ∈ tl /\ P p adv)
  | [], _ => Exists.intro [] (And.intro rfl (And.intro (fun _ _ h => absurd h List.not_mem_nil)
      (fun p hp => absurd hp List.not_mem_nil)))
  | q :: l, h => by
    cases buildS P len l (fun p hp => h p (List.Mem.tail _ hp)) with
    | intro tl htl =>
      cases h q (List.Mem.head _) with
      | intro a ha =>
        refine Exists.intro ((q, a) :: tl) (And.intro ?_ (And.intro ?_ ?_))
        · show q :: tl.map Prod.fst = q :: l
          rw [htl.1]
        · intro p adv hp
          cases hp with
          | head => exact ha.1
          | tail _ h' => exact htl.2.1 p adv h'
        · intro p hp
          cases hp with
          | head => exact Exists.intro a (And.intro (List.Mem.head _) ha.2)
          | tail _ h' =>
            cases htl.2.2 p h' with
            | intro adv hadv => exact Exists.intro adv (And.intro (List.Mem.tail _ hadv.1) hadv.2)

def TlShape (n m T : Nat) (tl : List ((Nat × Nat) × List Bool)) : Prop :=
  tl.map Prod.fst = splits m /\ (forall p adv, (p, adv) ∈ tl -> adv.length = (n * p.1 + n * p.2) * T)

def YaoLawB (M : OM) (encA : List Bool -> List Bool -> List Bool) (f : List Bool -> List Bool) (q : PE) : Prop :=
  forall (B : M.Prog) (e : PE), Exists fun A : M.Prog => Exists fun eA : PE =>
    forall (n : Nat) (advB : List Bool) (tl : List ((Nat × Nat) × List Bool)),
      TlShape n (mlen q n) (yT q e n) tl -> Exists fun advA : List Bool =>
      forall x, Hit M encA f B e n (mlen q n) (yT q e n) advB tl x ->
        invOut f x (M.run A (pe eA n) (encA advA (f x))) = true

theorem yaoB (M : OM) (encA : List Bool -> List Bool -> List Bool) (f : List Bool -> List Bool) (q : PE)
    (lf : Nat -> Nat) (hf : forall u, (f u).length = lf u.length)
    (hw : WeakOWa M encA f q) (hlaw : YaoLawB M encA f q) : StrongDP M encA f q := by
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
              have hall := core M encA f lf hf B e A eA n m (yT q e n) K advB advA tl htl hinv
              have hcg : count (good S n K m) (allBits n) * (pe q n + 1) <= pow2 n * pe q n :=
                Nat.le_trans (Nat.mul_le_mul_right _ (count_mono_len n _ _ hall)) (hn1 n hn1' advA)
              have hG : count (good S n K m) (allBits n) ^ m * pow2 n <= pow2 (n * m) := by
                rw [pow2_mulT n m]
                exact pow_bound _ (pe q n) n hcg
              have hs := yao_count S n K m
              rw [count_blocks n (good S n K m) m] at hs
              exact yao_arith _ _ _ m E (pow2 n) hm hN hG hs

end Found.Owf322

#print axioms Found.Owf322.buildS
#print axioms Found.Owf322.yaoB
