/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 14. found/Owf14 -- the counting core of Yao's direct product: a set S of m-tuples
  (strings of length n m) is covered by the tuples whose blocks are all good plus few others.

  Positions are the splits (i, j) with i + 1 + j = m (splits). For a position, the success
  count of x is posCnt S i j x = #{(r, w) : |r| = n i, |w| = n j, S (r ++ (x ++ w))}; x is good
  if K * posCnt >= 2^(n i + n j) at some position.
    * mem_splits, mem_shift, drop_drop', blk_app, allB_false: positions and blocks;
    * count_le_sumP, sumL_swap: counting with a list of side tests, swapping sums;
    * pos_bad: at one position, the tuples of S whose block there is bad, times K, are at most
      2^(n m);
    * yao_count: #S * K <= #{all blocks good} * K + m * 2^(n m).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf13

namespace Found.Owf14

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count)
open Found.Owf2 (bv count_mono)
open Found.Owf3 (add_mul' count_ext)
open Found.Owf5 (pow2_add)
open Found.Owf8 (sumL sumL_le_const len_allBits)
open Found.Owf9 (sumL_mulR sumL_add sumL_mono)
open Found.Owf10 (sumL_congr mul_comm' mul_assoc')
open Found.Owf13 (take_app_le drop_app_le allB count3)

def shiftS : List (Nat × Nat) -> List (Nat × Nat)
  | [] => []
  | p :: l => (p.1 + 1, p.2) :: shiftS l

def splits : Nat -> List (Nat × Nat)
  | 0 => []
  | m + 1 => (0, m) :: shiftS (splits m)

theorem mem_shift : forall (l : List (Nat × Nat)) (p : Nat × Nat), p ∈ l -> (p.1 + 1, p.2) ∈ shiftS l
  | [], _, h => absurd h (List.not_mem_nil)
  | q :: l, p, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (mem_shift l p h')

theorem shift_mem : forall (l : List (Nat × Nat)) (p : Nat × Nat), p ∈ shiftS l ->
    Exists fun q => q ∈ l /\ p = (q.1 + 1, q.2)
  | [], _, h => absurd h (List.not_mem_nil)
  | q :: l, p, h => by
    cases h with
    | head => exact Exists.intro q (And.intro (List.Mem.head _) rfl)
    | tail _ h' =>
      cases shift_mem l p h' with
      | intro q' hq => exact Exists.intro q' (And.intro (List.Mem.tail _ hq.1) hq.2)

theorem mem_splits : forall (m : Nat) (p : Nat × Nat), p ∈ splits m -> p.1 + 1 + p.2 = m
  | 0, _, h => absurd h (List.not_mem_nil)
  | m + 1, p, h => by
    cases h with
    | head => exact Nat.add_comm 1 m ▸ (Nat.zero_add (1 + m)).symm ▸ rfl
    | tail _ h' =>
      cases shift_mem _ p h' with
      | intro q hq =>
        rw [hq.2]
        show q.1 + 1 + 1 + q.2 = m + 1
        rw [Nat.add_right_comm (q.1 + 1) 1 q.2, mem_splits m q hq.1]

def blk (n i : Nat) (s : List Bool) : List Bool := List.take n (List.drop (n * i) s)

theorem drop_drop' : forall (a b : Nat) (s : List Bool), List.drop a (List.drop b s) = List.drop (b + a) s
  | a, 0, s => by rw [Nat.zero_add]; rfl
  | a, b + 1, [] => by
    show List.drop a [] = List.drop (b + 1 + a) []
    cases a with
    | zero => rfl
    | succ a => rfl
  | a, b + 1, _ :: s => by
    show List.drop a (List.drop b s) = List.drop (b + 1 + a) (_ :: s)
    rw [Nat.add_right_comm]
    exact drop_drop' a b s

theorem allB_false (n : Nat) (g : List Bool -> Bool) : forall (m : Nat) (s : List Bool), allB n g m s = false ->
    Exists fun p => p ∈ splits m /\ g (blk n p.1 s) = false
  | 0, _, h => Bool.noConfusion h
  | m + 1, s, h => by
    cases eg : g (List.take n s) with
    | false => exact Exists.intro (0, m) (And.intro (List.Mem.head _) eg)
    | true =>
      have h' : allB n g m (List.drop n s) = false := by
        have t : (g (List.take n s) && allB n g m (List.drop n s)) = false := h
        rw [eg] at t
        exact t
      cases allB_false n g m (List.drop n s) h' with
      | intro p hp =>
        refine Exists.intro (p.1 + 1, p.2) (And.intro (List.Mem.tail _ (mem_shift _ p hp.1)) ?_)
        show g (List.take n (List.drop (n * p.1 + n) s)) = false
        rw [Nat.add_comm (n * p.1) n, ← drop_drop']
        exact hp.2

theorem take_all' : forall x : List Bool, List.take x.length x = x
  | [] => rfl
  | b :: x => congrArg (b :: ·) (take_all' x)

theorem drop_all' : forall x : List Bool, List.drop x.length x = []
  | [] => rfl
  | _ :: x => drop_all' x

theorem drop_len : forall (r s : List Bool), List.drop r.length (r ++ s) = s
  | [], _ => rfl
  | _ :: r, s => drop_len r s

theorem blk_app (n i : Nat) (r x w : List Bool) (hr : r.length = n * i) (hx : x.length = n) :
    blk n i (r ++ (x ++ w)) = x := by
  show List.take n (List.drop (n * i) (r ++ (x ++ w))) = x
  rw [← hr, drop_len, take_app_le n x w (Nat.le_of_eq hx.symm), ← hx, take_all']

/-- Sum over a list of positions. -/
def sumP (f : Nat × Nat -> Nat) : List (Nat × Nat) -> Nat
  | [] => 0
  | p :: l => sumP f l + f p

theorem sumP_add (f g : Nat × Nat -> Nat) : forall l, sumP (fun p => f p + g p) l = sumP f l + sumP g l
  | [] => rfl
  | p :: l => by
    show sumP (fun p => f p + g p) l + (f p + g p) = sumP f l + f p + (sumP g l + g p)
    rw [sumP_add f g l, Nat.add_assoc, Nat.add_assoc, Nat.add_left_comm (f p) (sumP g l) (g p)]

theorem sumP_le (f : Nat × Nat -> Nat) (c : Nat) : forall l, (forall p, p ∈ l -> f p <= c) -> sumP f l <= l.length * c
  | [], _ => Nat.le_of_eq (Nat.zero_mul c).symm
  | p :: l, h => by
    show sumP f l + f p <= (l.length + 1) * c
    rw [add_mul', Nat.one_mul]
    exact Nat.add_le_add (sumP_le f c l (fun q hq => h q (List.Mem.tail _ hq))) (h p (List.Mem.head _))

theorem count_le_sumP (f g0 : List Bool -> Bool) (h : Nat × Nat -> List Bool -> Bool) (P : List (Nat × Nat))
    (hp : forall s, bv (f s) <= bv (g0 s) + sumP (fun p => bv (h p s)) P) : forall A,
    count f A <= count g0 A + sumP (fun p => count (h p) A) P
  | [] => Nat.le_of_eq (by
      show 0 = 0 + sumP (fun p => count (h p) []) P
      rw [Nat.zero_add]
      exact (zero_sum P).symm)
  | x :: A => by
    show count f A + bv (f x) <= count g0 A + bv (g0 x) + sumP (fun p => count (h p) A + bv (h p x)) P
    rw [sumP_add]
    have t := Nat.add_le_add (count_le_sumP f g0 h P hp A) (hp x)
    refine Nat.le_trans t (Nat.le_of_eq ?_)
    rw [Nat.add_assoc, Nat.add_assoc, Nat.add_left_comm (sumP _ P) (bv (g0 x)) _]
where
  zero_sum : forall P : List (Nat × Nat), sumP (fun p => count (h p) []) P = 0
    | [] => rfl
    | _ :: P => by
      show sumP (fun p => count (h p) []) P + 0 = 0
      rw [zero_sum P]

theorem sumL_swap (F : List Bool -> List Bool -> Nat) (B : List (List Bool)) : forall A : List (List Bool),
    sumL (fun r => sumL (fun x => F r x) B) A = sumL (fun x => sumL (fun r => F r x) A) B
  | [] => (zero_l B).symm
  | r :: A => by
    show sumL (fun r => sumL (fun x => F r x) B) A + sumL (fun x => F r x) B =
      sumL (fun x => sumL (fun r => F r x) A + F r x) B
    rw [sumL_swap F B A, sumL_add]
where
  zero_l : forall B : List (List Bool), sumL (fun x => sumL (fun r => F r x) []) B = 0
    | [] => rfl
    | _ :: B => by
      show sumL (fun x => sumL (fun r => F r x) []) B + 0 = 0
      rw [zero_l B]

section
variable (S : List Bool -> Bool) (n K : Nat)

def posCnt (i j : Nat) (x : List Bool) : Nat :=
  sumL (fun r => count (fun w => S (r ++ (x ++ w))) (allBits (n * j))) (allBits (n * i))

def goodAt (x : List Bool) (p : Nat × Nat) : Bool := Nat.ble (pow2 (n * p.1 + n * p.2)) (K * posCnt S n p.1 p.2 x)

def anyP (f : Nat × Nat -> Bool) : List (Nat × Nat) -> Bool
  | [] => false
  | p :: l => f p || anyP f l

def good (m : Nat) (x : List Bool) : Bool := anyP (goodAt S n K x) (splits m)

theorem anyP_false (f : Nat × Nat -> Bool) : forall l, anyP f l = false -> forall p, p ∈ l -> f p = false
  | [], _, _, h => absurd h (List.not_mem_nil)
  | q :: l, h, p, hp => by
    have h1 : f q = false := Found.Owf7.or_false_l h
    have h2 : anyP f l = false := Found.Owf7.or_false_r h
    cases hp with
    | head => exact h1
    | tail _ h' => exact anyP_false f l h2 p h'

theorem len_split (m : Nat) (p : Nat × Nat) (hp : p ∈ splits m) : n * m = n * p.1 + (n + n * p.2) := by
  rw [← mem_splits m p hp, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.add_assoc]

/-- One position: bad blocks inside S, weighted by K, are at most 2^(n m). -/
theorem pos_bad (m : Nat) (p : Nat × Nat) (hp : p ∈ splits m) :
    count (fun s => !(good S n K m (blk n p.1 s)) && S s) (allBits (n * m)) * K <= pow2 (n * m) := by
  rw [len_split n m p hp, count3]
  have e1 : forall r, InL r (allBits (n * p.1)) -> forall x, InL x (allBits n) ->
      count (fun w => !(good S n K m (blk n p.1 (r ++ (x ++ w)))) && S (r ++ (x ++ w))) (allBits (n * p.2)) =
        bv (!(good S n K m x)) * count (fun w => S (r ++ (x ++ w))) (allBits (n * p.2)) := by
    intro r hr x hx
    have hb : forall w, blk n p.1 (r ++ (x ++ w)) = x := fun w =>
      blk_app n p.1 r x w (allBits_len _ r hr) (allBits_len _ x hx)
    cases eg : good S n K m x with
    | true =>
      rw [Found.Owf2.count_zero _ (fun w => by rw [hb w, eg]; rfl)]
      exact (Nat.zero_mul _).symm
    | false =>
      rw [count_ext _ _ (fun w => by rw [hb w, eg])]
      exact (Nat.one_mul _).symm
  rw [sumL_congr_mem2 _ _ _ (fun r hr => sumL_congr_mem2 _ _ _ (fun x hx => e1 r hr x hx)), sumL_swap,
    ← sumL_mulR]
  have e2 : forall x, InL x (allBits n) ->
      sumL (fun r => bv (!(good S n K m x)) * count (fun w => S (r ++ (x ++ w))) (allBits (n * p.2))) (allBits (n * p.1)) * K
        <= pow2 (n * p.1 + n * p.2) := by
    intro x _
    rw [sumL_mulL', mul_assoc', mul_comm' _ K]
    cases eg : good S n K m x with
    | true =>
      show 0 * _ <= _
      rw [Nat.zero_mul]
      exact Nat.zero_le _
    | false =>
      have hgp : goodAt S n K x p = false := anyP_false _ _ eg p hp
      have hlt : Not (pow2 (n * p.1 + n * p.2) <= K * posCnt S n p.1 p.2 x) := fun hle => by
        have t : Nat.ble (pow2 (n * p.1 + n * p.2)) (K * posCnt S n p.1 p.2 x) = true := Nat.ble_eq_true_of_le hle
        rw [show goodAt S n K x p = Nat.ble _ _ from rfl] at hgp
        rw [hgp] at t
        exact Bool.noConfusion t
      show 1 * (K * posCnt S n p.1 p.2 x) <= _
      rw [Nat.one_mul]
      exact Nat.le_of_lt (Nat.lt_of_not_le hlt)
  refine Nat.le_trans (sumL_mono_mem _ _ _ e2) ?_
  have t := sumL_le_const (fun _ => pow2 (n * p.1 + n * p.2)) (pow2 (n * p.1 + n * p.2)) (allBits n)
    (fun _ _ => Nat.le_refl _)
  rw [len_allBits, ← pow2_add] at t
  refine Nat.le_trans t (Nat.le_of_eq ?_)
  rw [Nat.add_left_comm n (n * p.1) (n * p.2)]
where
  sumL_congr_mem2 (f g : List Bool -> Nat) : forall A : List (List Bool),
      (forall x, InL x A -> f x = g x) -> sumL f A = sumL g A
    | [], _ => rfl
    | x :: A, h => by
      show sumL f A + f x = sumL g A + g x
      rw [sumL_congr_mem2 f g A (fun y hy => h y (Or.inr hy)), h x (Or.inl rfl)]
  sumL_mulL' (c : Nat) (f : List Bool -> Nat) : forall A : List (List Bool),
      sumL (fun r => c * f r) A = c * sumL f A
    | [] => rfl
    | x :: A => by
      show sumL (fun r => c * f r) A + c * f x = c * (sumL f A + f x)
      rw [sumL_mulL' c f A, Nat.mul_add]
  sumL_mono_mem (f g : List Bool -> Nat) : forall A : List (List Bool),
      (forall x, InL x A -> f x <= g x) -> sumL f A <= sumL g A
    | [], _ => Nat.le_refl 0
    | x :: A, h => Nat.add_le_add (sumL_mono_mem f g A (fun y hy => h y (Or.inr hy))) (h x (Or.inl rfl))
  le_of_eq_zero_left {c : Nat} : 0 * c <= c := by rw [Nat.zero_mul]; exact Nat.zero_le c

theorem len_splits : forall m, (splits m).length = m
  | 0 => rfl
  | m + 1 => congrArg Nat.succ (len_shift (splits m) |>.trans (len_splits m))
where
  len_shift : forall l : List (Nat × Nat), (shiftS l).length = l.length
    | [] => rfl
    | _ :: l => congrArg Nat.succ (len_shift l)

/-- Yao's counting core. -/
theorem yao_count (m : Nat) :
    count S (allBits (n * m)) * K <= count (allB n (good S n K m) m) (allBits (n * m)) * K + m * pow2 (n * m) := by
  have hp : forall s, bv (S s) <= bv (allB n (good S n K m) m s) +
      sumP (fun p => bv (!(good S n K m (blk n p.1 s)) && S s)) (splits m) := by
    intro s
    cases eS : S s with
    | false => exact Nat.zero_le _
    | true =>
      cases eA : allB n (good S n K m) m s with
      | true => exact Nat.le_add_right _ _
      | false =>
        cases allB_false n _ m s eA with
        | intro p hp =>
          refine Nat.le_trans ?_ (Nat.le_add_left _ _)
          exact one_le_sumP _ _ p hp.1 (by rw [hp.2]; exact Nat.le_refl 1)
  have hc := count_le_sumP S _ _ (splits m) hp (allBits (n * m))
  refine Nat.le_trans (Nat.mul_le_mul_right K hc) ?_
  rw [add_mul']
  refine Nat.add_le_add_left ?_ _
  rw [← sumP_mulR]
  have t := sumP_le _ (pow2 (n * m)) (splits m) (fun p hp => pos_bad S n K m p hp)
  rw [len_splits] at t
  exact t
where
  one_le_sumP (f : Nat × Nat -> Nat) : forall (l : List (Nat × Nat)) (p : Nat × Nat), p ∈ l -> 1 <= f p -> 1 <= sumP f l
    | [], _, h, _ => absurd h (List.not_mem_nil)
    | q :: l, p, h, hf => by
      cases h with
      | head => exact Nat.le_trans hf (Nat.le_add_left _ _)
      | tail _ h' => exact Nat.le_trans (one_le_sumP f l p h' hf) (Nat.le_add_right _ _)
  sumP_mulR (f : Nat × Nat -> Nat) (c : Nat) : forall l, sumP (fun p => f p * c) l = sumP f l * c
    | [] => (Nat.zero_mul c).symm
    | p :: l => by
      show sumP (fun p => f p * c) l + f p * c = (sumP f l + f p) * c
      rw [sumP_mulR f c l, add_mul']

end

end Found.Owf14

#print axioms Found.Owf14.mem_shift
#print axioms Found.Owf14.shift_mem
#print axioms Found.Owf14.mem_splits
#print axioms Found.Owf14.drop_drop'
#print axioms Found.Owf14.allB_false
#print axioms Found.Owf14.take_all'
#print axioms Found.Owf14.drop_all'
#print axioms Found.Owf14.drop_len
#print axioms Found.Owf14.blk_app
#print axioms Found.Owf14.sumP_add
#print axioms Found.Owf14.sumP_le
#print axioms Found.Owf14.count_le_sumP
#print axioms Found.Owf14.sumL_swap
#print axioms Found.Owf14.anyP_false
#print axioms Found.Owf14.len_split
#print axioms Found.Owf14.pos_bad
#print axioms Found.Owf14.len_splits
#print axioms Found.Owf14.yao_count
