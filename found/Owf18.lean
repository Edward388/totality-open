/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 18. found/Owf18 -- Yao's amplification (advice version): a weak one-way function
  gives a strong one-way direct product.

    * WeakOWa: every advice inverter with polynomial budget fails on at least a 1/(q+1) share
      of the n-bit strings, for large n;
    * succS: an advice inverter B for the direct product of m blocks succeeds on z;
    * StrongDP: every such B succeeds on at most a 1/(e+2) share of the strings of length n m,
      m = (q(n) + 1) n, for large n;
    * YaoLaw: the search program A (try every position and every trial of its advice, run B on
      the tuple with f x put at the position, keep a block mapping to f x) exists;
    * core: A inverts every good point;
    * yao_arith, pow_bound: the arithmetic of the bound;
    * yao: WeakOWa and YaoLaw give StrongDP.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf17

namespace Found.Owf18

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

/-- Number of blocks of the direct product. -/
def mlen (q : PE) (n : Nat) : Nat := (pe q n + 1) * n

/-- Number of trials per position. -/
def yT (q e : PE) (n : Nat) : Nat := (mlen q n * ((pe e n + 2) + (pe e n + 2)) + 1) * (n + 1)

def WeakOWa (M : OM) (encA : List Bool -> List Bool -> List Bool) (f : List Bool -> List Bool) (q : PE) : Prop :=
  forall (A : M.Prog) (eA : PE), Exists fun n0 => forall n, n0 <= n -> forall adv : List Bool,
    count (fun x => invOut f x (M.run A (pe eA n) (encA adv (f x)))) (allBits n) * (pe q n + 1) <= pow2 n * pe q n

def okT (n m : Nat) (f : List Bool -> List Bool) (z : List Bool) : Option (List Bool) -> Bool
  | none => false
  | some z' => Nat.beq z'.length (n * m) && beqL (Fimg n f m z') (Fimg n f m z)

def succS (M : OM) (encA : List Bool -> List Bool -> List Bool) (f : List Bool -> List Bool) (B : M.Prog) (e : PE)
    (n m : Nat) (advB z : List Bool) : Bool :=
  okT n m f z (M.run B (pe e n) (encA advB (Fimg n f m z)))

def StrongDP (M : OM) (encA : List Bool -> List Bool -> List Bool) (f : List Bool -> List Bool) (q : PE) : Prop :=
  forall (B : M.Prog) (e : PE), Exists fun n0 => forall n, n0 <= n -> forall advB : List Bool,
    count (succS M encA f B e n (mlen q n) advB) (allBits (n * mlen q n)) * (pe e n + 2) <= pow2 (n * mlen q n)

/-- The trial u at position (i, j) puts x between take (n i) u and drop (n i) u. -/
def hitH (M : OM) (encA : List Bool -> List Bool -> List Bool) (f : List Bool -> List Bool) (B : M.Prog) (e : PE)
    (n m : Nat) (advB : List Bool) (i j : Nat) (x u : List Bool) : Bool :=
  Nat.beq u.length (n * i + n * j) && succS M encA f B e n m advB (List.take (n * i) u ++ (x ++ List.drop (n * i) u))

/-- Some trial of the advice list at some position makes B return a tuple whose block maps to f x. -/
def Hit (M : OM) (encA : List Bool -> List Bool -> List Bool) (f : List Bool -> List Bool) (B : M.Prog) (e : PE)
    (n m T : Nat) (advB : List Bool) (tl : List ((Nat × Nat) × List Bool)) (x : List Bool) : Prop :=
  Exists fun p : Nat × Nat => Exists fun adv : List Bool => (p, adv) ∈ tl /\ p ∈ splits m /\
    Exists fun k : Nat × Nat => k ∈ splits T /\ Exists fun z : List Bool =>
      M.run B (pe e n) (encA advB (Fimg n f p.1 (List.take (n * p.1) (blk (n * p.1 + n * p.2) k.1 adv)) ++
        (f x ++ Fimg n f p.2 (List.drop (n * p.1) (blk (n * p.1 + n * p.2) k.1 adv))))) = some z /\
      f (blk n p.1 z) = f x

/-- The search program: it only sees f x and its advice, and it checks its answer. -/
def YaoLaw (M : OM) (encA : List Bool -> List Bool -> List Bool) (f : List Bool -> List Bool) (q : PE) : Prop :=
  forall (B : M.Prog) (e : PE), Exists fun A : M.Prog => Exists fun eA : PE =>
    forall (n : Nat) (advB : List Bool) (tl : List ((Nat × Nat) × List Bool)), Exists fun advA : List Bool =>
      forall x, Hit M encA f B e n (mlen q n) (yT q e n) advB tl x ->
        invOut f x (M.run A (pe eA n) (encA advA (f x))) = true

theorem beq_self : forall k : Nat, Nat.beq k k = true
  | 0 => rfl
  | k + 1 => beq_self k

theorem fimg3 (n i j : Nat) (f : List Bool -> List Bool) (r x w : List Bool) (hr : r.length = n * i)
    (hx : x.length = n) : Fimg n f (i + (1 + j)) (r ++ (x ++ w)) = Fimg n f i r ++ (f x ++ Fimg n f j w) := by
  rw [Found.Owf13.Fimg_app n f (1 + j) (x ++ w) i r hr]
  refine congrArg (Fimg n f i r ++ ·) ?_
  rw [Nat.add_comm 1 j]
  show f (List.take n (x ++ w)) ++ Fimg n f j (List.drop n (x ++ w)) = f x ++ Fimg n f j w
  rw [take_app_le n x w (Nat.le_of_eq hx.symm), Found.Owf13.drop_app_le n x w (Nat.le_of_eq hx.symm),
    ← hx, take_all', Found.Owf14.drop_all']
  rfl

theorem anyP_true (g : Nat × Nat -> Bool) : forall l, anyP g l = true -> Exists fun p => p ∈ l /\ g p = true
  | [], h => Bool.noConfusion h
  | q :: l, h => by
    cases eg : g q with
    | true => exact Exists.intro q (And.intro (List.Mem.head _) eg)
    | false =>
      have h' : anyP g l = true := by
        have t : (g q || anyP g l) = true := h
        rw [eg] at t
        exact t
      cases anyP_true g l h' with
      | intro p hp => exact Exists.intro p (And.intro (List.Mem.tail _ hp.1) hp.2)

theorem build (P : Nat × Nat -> List Bool -> Prop) : forall l : List (Nat × Nat),
    (forall p, p ∈ l -> Exists fun adv => P p adv) ->
    Exists fun tl : List ((Nat × Nat) × List Bool) => forall p, p ∈ l -> Exists fun adv => (p, adv) ∈ tl /\ P p adv
  | [], _ => Exists.intro [] (fun p hp => absurd hp List.not_mem_nil)
  | q :: l, h => by
    cases build P l (fun p hp => h p (List.Mem.tail _ hp)) with
    | intro tl htl =>
      cases h q (List.Mem.head _) with
      | intro a ha =>
        refine Exists.intro ((q, a) :: tl) (fun p hp => ?_)
        cases hp with
        | head => exact Exists.intro a (And.intro (List.Mem.head _) ha)
        | tail _ h' =>
          cases htl p h' with
          | intro b hb => exact Exists.intro b (And.intro (List.Mem.tail _ hb.1) hb.2)

theorem sumL_congr_mem (g h : List Bool -> Nat) : forall A : List (List Bool),
    (forall x, InL x A -> g x = h x) -> sumL g A = sumL h A
  | [], _ => rfl
  | x :: A, hh => by
    show sumL g A + g x = sumL h A + h x
    rw [sumL_congr_mem g h A (fun y hy => hh y (Or.inr hy)), hh x (Or.inl rfl)]

/-- Hits of position (i, j) are counted by posCnt. -/
theorem cnt_hit (M : OM) (encA : List Bool -> List Bool -> List Bool) (f : List Bool -> List Bool) (B : M.Prog)
    (e : PE) (n m : Nat) (advB : List Bool) (i j : Nat) (x : List Bool) :
    count (hitH M encA f B e n m advB i j x) (allBits (n * i + n * j)) =
      posCnt (succS M encA f B e n m advB) n i j x := by
  rw [Found.Owf3.count_ext_len (n * i + n * j) (hitH M encA f B e n m advB i j x)
    (fun u => succS M encA f B e n m advB (List.take (n * i) u ++ (x ++ List.drop (n * i) u)))
    (fun u hu => by
      show (Nat.beq u.length (n * i + n * j) && _) = _
      rw [hu, beq_self]
      rfl), count_split (n * j) (n * i)]
  refine sumL_congr_mem _ _ (allBits (n * i)) (fun r hr => ?_)
  refine Found.Owf3.count_ext _ _ (fun s => ?_) (allBits (n * j))
  have hl : r.length = n * i := allBits_len _ r hr
  show succS M encA f B e n m advB (List.take (n * i) (r ++ s) ++ (x ++ List.drop (n * i) (r ++ s))) =
    succS M encA f B e n m advB (r ++ (x ++ s))
  rw [← hl, take_app_le r.length r s (Nat.le_refl _), take_all', drop_len]

/-- The search program inverts every good point. -/
theorem core (M : OM) (encA : List Bool -> List Bool -> List Bool) (f : List Bool -> List Bool) (lf : Nat -> Nat)
    (hf : forall u, (f u).length = lf u.length) (B : M.Prog) (e : PE) (A : M.Prog) (eA : PE)
    (n m T K : Nat) (advB advA : List Bool) (tl : List ((Nat × Nat) × List Bool))
    (htl : forall p, p ∈ splits m -> Exists fun adv => (p, adv) ∈ tl /\ forall x, x.length = n ->
      goodAt (succS M encA f B e n m advB) n K x p = true ->
        miss (n * p.1 + n * p.2) T (hitH M encA f B e n m advB p.1 p.2 x) adv = false)
    (hlaw : forall x, Hit M encA f B e n m T advB tl x -> invOut f x (M.run A (pe eA n) (encA advA (f x))) = true) :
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
        apply hlaw x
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
theorem pow_bound (c Q n : Nat) (h : c * (Q + 1) <= pow2 n * Q) :
    c ^ ((Q + 1) * n) * pow2 n <= pow2 n ^ ((Q + 1) * n) := by
  let T := (Q + 1) * n
  have h1 : c ^ T * (Q + 1) ^ T <= pow2 n ^ T * Q ^ T := by
    rw [← mul_pow', ← mul_pow']
    exact pow_le_base h T
  have h2 : Q ^ T * pow2 n <= (Q + 1) ^ T := by
    have t := miss_pow Q n
    rw [Found.Owf16.miss_le.two_pow] at t
    exact t
  have h3 : (Q + 1) ^ T * (c ^ T * pow2 n) <= (Q + 1) ^ T * pow2 n ^ T :=
    calc (Q + 1) ^ T * (c ^ T * pow2 n) = (c ^ T * (Q + 1) ^ T) * pow2 n := by
          rw [← mul_assoc', mul_comm' ((Q + 1) ^ T) (c ^ T)]
      _ <= (pow2 n ^ T * Q ^ T) * pow2 n := Nat.mul_le_mul_right _ h1
      _ = pow2 n ^ T * (Q ^ T * pow2 n) := mul_assoc' _ _ _
      _ <= pow2 n ^ T * (Q + 1) ^ T := Nat.mul_le_mul_left _ h2
      _ = (Q + 1) ^ T * pow2 n ^ T := mul_comm' _ _
  exact mul_cancel_le _ _ _ (Found.Owf16.miss_le.one_le_pow Q T) h3

/-- The final arithmetic, with K = m (E + E) + 1. -/
theorem yao_arith (s G P m E N : Nat) (hm : 1 <= m) (hN : E + E + 1 <= N) (hG : G * N <= P)
    (hs : s * (m * (E + E) + 1) <= G * (m * (E + E) + 1) + m * P) : s * E <= P := by
  let K := m * (E + E) + 1
  have hK : K <= m * N :=
    calc K <= m * (E + E) + m := Nat.add_le_add_left hm _
      _ = m * (E + E + 1) := (Nat.mul_succ m (E + E)).symm
      _ <= m * N := Nat.mul_le_mul_left m hN
  have hEK : K * E + E * (m * N) <= K * N :=
    calc K * E + E * (m * N) <= (m * N) * E + E * (m * N) := Nat.add_le_add_right (Nat.mul_le_mul_right E hK) _
      _ = E * (m * N) + E * (m * N) := by rw [mul_comm' (m * N) E]
      _ = (E + E) * (m * N) := (add_mul' E E (m * N)).symm
      _ = m * (E + E) * N := by
          rw [mul_comm' (E + E) (m * N), mul_assoc', mul_comm' N (E + E), ← mul_assoc']
      _ <= K * N := Nat.mul_le_mul_right N (Nat.le_succ _)
  have hmain : s * E * (K * N) <= P * (K * N) :=
    calc s * E * (K * N) = (s * K) * (N * E) := by
          rw [mul_assoc', mul_assoc', mul_comm' E (K * N), mul_assoc']
      _ <= (G * K + m * P) * (N * E) := Nat.mul_le_mul_right _ hs
      _ = G * N * (K * E) + m * N * (P * E) := by rw [add_mul', swap4 G K N E, swap4 m P N E]
      _ <= P * (K * E) + m * N * (P * E) := Nat.add_le_add_right (Nat.mul_le_mul_right _ hG) _
      _ = P * (K * E + E * (m * N)) := by
          rw [Nat.mul_add, mul_comm' (m * N) (P * E), mul_assoc']
      _ <= P * (K * N) := Nat.mul_le_mul_left P hEK
  have hKN : 1 <= K * N := Nat.mul_le_mul (Nat.succ_pos _) (Nat.le_trans (Nat.succ_pos _) hN)
  rw [mul_comm' (s * E), mul_comm' P] at hmain
  exact mul_cancel_le _ _ _ hKN hmain

theorem le_of_ble {a b : Nat} (h : Nat.ble a b = true) : a <= b := Nat.le_of_ble_eq_true h

/-- Count bound from a pointwise implication on strings of length n. -/
theorem count_mono_len (n : Nat) (g h : List Bool -> Bool) (hh : forall x, x.length = n -> g x = true -> h x = true) :
    count g (allBits n) <= count h (allBits n) := by
  rw [Found.Owf3.count_ext_len n g (fun x => g x && h x) (fun x hx => by
    cases eg : g x with
    | false => rfl
    | true => rw [hh x hx eg]; rfl)]
  exact count_mono _ _ (fun u hu => Found.Owf2.and_right hu) _

/-- Yao's amplification: a weak one-way function (advice version) has a strong direct product. -/
theorem yao (M : OM) (encA : List Bool -> List Bool -> List Bool) (f : List Bool -> List Bool) (q : PE)
    (lf : Nat -> Nat) (hf : forall u, (f u).length = lf u.length)
    (hw : WeakOWa M encA f q) (hlaw : YaoLaw M encA f q) : StrongDP M encA f q := by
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
          cases build (fun p adv => forall x, x.length = n -> goodAt S n K x p = true ->
              miss (n * p.1 + n * p.2) (yT q e n) (hitH M encA f B e n m advB p.1 p.2 x) adv = false) (splits m)
              (fun p hp => match hadv p hp with
                | Exists.intro adv ha => Exists.intro adv ha.2) with
          | intro tl htl =>
            cases hA n advB tl with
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

end Found.Owf18

#print axioms Found.Owf18.beq_self
#print axioms Found.Owf18.fimg3
#print axioms Found.Owf18.anyP_true
#print axioms Found.Owf18.build
#print axioms Found.Owf18.sumL_congr_mem
#print axioms Found.Owf18.cnt_hit
#print axioms Found.Owf18.core
#print axioms Found.Owf18.pow_bound
#print axioms Found.Owf18.yao_arith
#print axioms Found.Owf18.le_of_ble
#print axioms Found.Owf18.count_mono_len
#print axioms Found.Owf18.yao
