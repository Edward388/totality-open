/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 193. found/Pnp193 -- the Shannon--Riordan counting lemma (open lemma O2 of
  OPEN_LEMMAS_PNP): for every n some function of n bits needs formulas with
  2^n <= 4 (n + 1) (gates + 1).

    * blk n g: the tables pushed by the postfix words of length 2g + 1 over syms n, kept only
      when 4 (n + 1) (g + 1) < 2^n; tabsC n G: the blocks for g <= G;
    * K_le: 2n + 6 <= 2^(n + 3); pw_bound: (2n + 6)^e <= 2^((n + 3) e);
    * blk_size: |blk n g| 2^(n + 2) <= 2^(2^n); tabs_lt: |tabsC n (2^n)| < 2^(2^n);
    * tab_mem: the table of a formula with variables below n and few gates is in tabsC;
    * o2: the statement of O2 (with Pnp1.pow2), through Pnp17.missing and Pnp191.tt_fT.
  The property "needs many gates" is large (natural proofs), so O2 stays a tool and is not
  used for the main conclusion (PNP_MAP.md). ASCII forms only. CIC dependence: none.
-/
import found.Pnp192
import found.Owf5

namespace Found.Pnp193

open Found.Pnp1 (Fm ev gates read)
open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf5 (pow2_add pow2_mono)
open Found.Pnp98 (mul_add' add_mul' mul_le_r)
open Found.Pnp191 (asg read_asg mapB tt fT tt_fT cut gates_cut ev_cut vars_cut VarsLt)
open Found.Pnp192 (Sym syms run post ttF run_post len_post post_in allSeq len_allSeq mem_allSeq len_syms
  mem_app_l mem_app_r len_app)

def topT : List (List Bool) -> List Bool
  | [] => []
  | t :: _ => t

def mapT (n : Nat) : List (List Sym) -> List (List Bool)
  | [] => []
  | w :: L => topT (run n w []) :: mapT n L

theorem len_mapT (n : Nat) : forall L, (mapT n L).length = L.length
  | [] => rfl
  | _ :: L => congrArg Nat.succ (len_mapT n L)

theorem mem_mapT (n : Nat) (w : List Sym) : forall L, w ∈ L -> topT (run n w []) ∈ mapT n L
  | [], h => nomatch h
  | _ :: L, h => by
    cases Found.Pnp115.mem_cons_cases h with
    | inl e => rw [e]; exact List.Mem.head _
    | inr t => exact List.Mem.tail _ (mem_mapT n w L t)

def cnd (n g : Nat) : Bool := Nat.blt (4 * (n + 1) * (g + 1)) (pow2 n)

def blk (n g : Nat) : List (List Bool) := cond (cnd n g) (mapT n (allSeq (syms n) (g + g + 1))) []

def tabsC (n : Nat) : Nat -> List (List Bool)
  | 0 => blk n 0
  | G + 1 => tabsC n G ++ blk n (G + 1)

theorem two_mul'' : forall n : Nat, 2 * n = n + n
  | 0 => rfl
  | n + 1 => by
    show 2 * n + 2 = n + 1 + n + 1
    rw [two_mul'' n, Nat.add_right_comm n 1 n]

theorem K_le : forall n : Nat, n + n + 6 <= pow2 (n + 3)
  | 0 => Nat.le_of_ble_eq_true rfl
  | n + 1 => by
    have ih := K_le n
    show n + 1 + (n + 1) + 6 <= pow2 (n + 3) + pow2 (n + 3)
    have e : n + 1 + (n + 1) + 6 = (n + n + 6) + 2 := by
      rw [Nat.add_right_comm n 1 (n + 1)]
      show n + (n + 1) + 1 + 6 = n + n + 6 + 2
      rw [Nat.add_succ n n]
    rw [e]
    have two : 2 <= pow2 (n + 3) := Nat.le_trans (Nat.le_of_ble_eq_true rfl : 2 <= 6)
      (Nat.le_trans (Nat.le_add_left 6 (n + n)) ih)
    exact Nat.add_le_add ih two

theorem pw_bound (n : Nat) : forall e, (n + n + 6) ^ e <= pow2 ((n + 3) * e)
  | 0 => Nat.le_refl 1
  | e + 1 => by
    show (n + n + 6) ^ e * (n + n + 6) <= pow2 ((n + 3) * e + (n + 3))
    rw [pow2_add]
    exact Nat.mul_le_mul (pw_bound n e) (K_le n)

theorem key (n g : Nat) (hn : 1 <= n) : (n + 3) * (g + g + 1) + (n + 2) + 1 <= 4 * (n + 1) * (g + 1) := by
  show (n + 3) * (g + g + 1 + 1) <= 4 * (n + 1) * (g + 1)
  have e1 : g + g + 1 + 1 = (g + 1) + (g + 1) := by
    show g + g + 1 + 1 = g + 1 + g + 1
    rw [Nat.add_right_comm g 1 g]
  rw [e1, mul_add']
  have a : n + 3 <= 2 * (n + 1) := by
    show n + 3 <= 2 * n + 2
    rw [two_mul'']
    exact Nat.add_le_add_right (Nat.add_le_add_left hn n) 2
  have b : (n + 3) * (g + 1) <= 2 * (n + 1) * (g + 1) := mul_le_r a (g + 1)
  have c : 4 * (n + 1) * (g + 1) = 2 * (n + 1) * (g + 1) + 2 * (n + 1) * (g + 1) := by
    rw [← add_mul', ← add_mul' 2 2 (n + 1)]
  rw [c]
  exact Nat.add_le_add b b

theorem cnd_true (n g : Nat) (h : cnd n g = true) : 4 * (n + 1) * (g + 1) + 1 <= pow2 n := Nat.le_of_ble_eq_true h

theorem n_pos (n g : Nat) (h : 4 * (n + 1) * (g + 1) + 1 <= pow2 n) : 1 <= n := by
  cases n with
  | succ m => exact Nat.succ_le_succ (Nat.zero_le m)
  | zero =>
    have t : 4 * 1 * (g + 1) + 1 <= 1 := h
    have u : 1 <= 4 * 1 * (g + 1) := by
      rw [Nat.mul_one, Nat.mul_succ]
      exact Nat.le_add_left _ _
    exact absurd (Nat.le_trans (Nat.succ_le_succ u) t) (Nat.not_succ_le_self 1)

theorem blk_size (n g : Nat) : (blk n g).length * pow2 (n + 2) <= pow2 (pow2 n) := by
  unfold blk
  cases h : cnd n g with
  | false =>
    show 0 * pow2 (n + 2) <= pow2 (pow2 n)
    rw [Found.Pnp97.zero_mul']
    exact Nat.zero_le _
  | true =>
    show (mapT n (allSeq (syms n) (g + g + 1))).length * pow2 (n + 2) <= pow2 (pow2 n)
    rw [len_mapT, len_allSeq, len_syms]
    have hc := cnd_true n g h
    have hk := key n g (n_pos n g hc)
    have ex : (n + 3) * (g + g + 1) + (n + 2) <= pow2 n :=
      Nat.le_trans (Nat.le_succ _) (Nat.le_trans hk (Nat.le_trans (Nat.le_succ _) hc))
    refine Nat.le_trans (mul_le_r (pw_bound n (g + g + 1)) _) ?_
    rw [← pow2_add]
    exact pow2_mono _ _ ex

theorem tabs_size (n : Nat) : forall G, (tabsC n G).length * pow2 (n + 2) <= (G + 1) * pow2 (pow2 n)
  | 0 => by
    show (blk n 0).length * pow2 (n + 2) <= 1 * pow2 (pow2 n)
    rw [Nat.one_mul]
    exact blk_size n 0
  | G + 1 => by
    show (tabsC n G ++ blk n (G + 1)).length * pow2 (n + 2) <= (G + 1 + 1) * pow2 (pow2 n)
    rw [len_app, add_mul', Nat.succ_mul]
    exact Nat.add_le_add (tabs_size n G) (blk_size n (G + 1))

theorem pow2_pos' : forall n, 1 <= pow2 n
  | 0 => Nat.le_refl 1
  | n + 1 => Nat.le_trans (pow2_pos' n) (Nat.le_add_right _ _)

theorem tabs_lt (n : Nat) : (tabsC n (pow2 n)).length < pow2 (pow2 n) := by
  have s := tabs_size n (pow2 n)
  have q : pow2 n + 1 < pow2 (n + 2) := by
    show pow2 n + 1 < pow2 n + pow2 n + (pow2 n + pow2 n)
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (pow2_pos' n) (pow2 n))
      (Nat.lt_add_of_pos_right (Nat.le_trans (pow2_pos' n) (Nat.le_add_right _ _)))
  cases Nat.lt_or_ge (tabsC n (pow2 n)).length (pow2 (pow2 n)) with
  | inl t => exact t
  | inr t =>
    have w : (pow2 n + 1) * pow2 (pow2 n) + pow2 (pow2 n) <= pow2 (n + 2) * pow2 (pow2 n) := by
      have h0 := mul_le_r q (pow2 (pow2 n))
      rw [Nat.succ_mul] at h0
      exact h0
    have u : pow2 (n + 2) * pow2 (pow2 n) <= (pow2 n + 1) * pow2 (pow2 n) := by
      rw [Nat.mul_comm (pow2 (n + 2)) (pow2 (pow2 n))]
      exact Nat.le_trans (mul_le_r t (pow2 (n + 2))) s
    exact absurd (Nat.le_trans w u) (Nat.not_le_of_lt (Nat.lt_add_of_pos_right (pow2_pos' _)))

theorem mem_blk (n g : Nat) (h : cnd n g = true) (x : List Bool) (hx : x ∈ mapT n (allSeq (syms n) (g + g + 1))) :
    x ∈ blk n g := by
  unfold blk
  rw [h]
  exact hx

theorem mem_tabsC (n g : Nat) (x : List Bool) (hx : x ∈ blk n g) : forall G, g <= G -> x ∈ tabsC n G
  | 0, h => by
    cases h
    exact hx
  | G + 1, h => by
    show x ∈ tabsC n G ++ blk n (G + 1)
    cases Found.Pnp115.lt_succ_cases (Nat.lt_succ_of_le h) with
    | inl lt => exact mem_app_l _ (mem_tabsC n g x hx G (Nat.le_of_lt_succ lt))
    | inr e => rw [e] at hx; exact mem_app_r _ _ hx

theorem tab_mem (n : Nat) (F : Fm) (hv : VarsLt n F) (hc : cnd n (gates F) = true) (hg : gates F <= pow2 n) :
    ttF n false F ∈ tabsC n (pow2 n) := by
  have hw : post false F ∈ allSeq (syms n) (gates F + gates F + 1) := by
    have t := mem_allSeq (syms n) (post false F) (post_in n F false hv)
    rw [len_post] at t
    exact t
  have e : topT (run n (post false F) []) = ttF n false F := by rw [run_post]; rfl
  have m := mem_mapT n _ _ hw
  rw [e] at m
  exact mem_tabsC n _ _ (mem_blk n _ hc _ m) _ hg

theorem inL_of_mem (p : List Bool) : forall A : List (List Bool), p ∈ A -> InL p A
  | [], h => nomatch h
  | _ :: A, h => by
    cases Found.Pnp115.mem_cons_cases h with
    | inl e => exact Or.inl e
    | inr t => exact Or.inr (inL_of_mem p A t)

theorem mapB_congr_mem (g h : List Bool -> Bool) : forall A : List (List Bool), (forall x, InL x A -> g x = h x) ->
    mapB g A = mapB h A
  | [], _ => rfl
  | x :: A, e => by
    show g x :: mapB g A = h x :: mapB h A
    rw [e x (Or.inl rfl), mapB_congr_mem g h A (fun y hy => e y (Or.inr hy))]

theorem pow2_eq : forall n, Found.Pnp1.pow2 n = pow2 n
  | 0 => rfl
  | n + 1 => by
    show Found.Pnp1.pow2 n + Found.Pnp1.pow2 n = pow2 n + pow2 n
    rw [pow2_eq n]

/-- O2: some function of n bits needs formulas with 2^n <= 4 (n + 1) (gates + 1). -/
theorem o2 (n : Nat) : Exists fun f : List Bool -> Bool => forall F : Fm,
    (forall a, ev a F = f (read a 0 n)) -> Found.Pnp1.pow2 n <= 4 * (n + 1) * (gates F + 1) := by
  cases Found.Pnp17.missing (pow2 n) (tabsC n (pow2 n)) (tabs_lt n) with
  | intro p hp =>
    refine Exists.intro (fT n p) (fun F hF => ?_)
    rw [pow2_eq]
    cases Nat.lt_or_ge (4 * (n + 1) * (gates F + 1)) (pow2 n) with
    | inr t => exact t
    | inl t =>
      have hc : cnd n (gates (cut n F)) = true := by
        rw [gates_cut]
        exact Nat.ble_eq_true_of_le t
      have hg : gates (cut n F) <= pow2 n := by
        rw [gates_cut]
        have u : gates F + 1 <= 4 * (n + 1) * (gates F + 1) := by
          rw [Nat.mul_comm]
          exact Nat.le_mul_of_pos_right _ (Nat.mul_le_mul (Nat.le_of_ble_eq_true rfl : 1 <= 4) (Nat.succ_le_succ (Nat.zero_le n)))
        exact Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans u (Nat.le_of_lt t)))
      have m := tab_mem n (cut n F) (vars_cut n F) hc hg
      have et : ttF n false (cut n F) = p := by
        show mapB (fun x => ev (asg x) (cut n F)) (allBits n) = p
        rw [mapB_congr_mem _ (fun x => fT n p x) (allBits n) (fun x hx => by
          have hl : x.length = n := allBits_len n x hx
          have t1 := ev_cut x F
          rw [hl] at t1
          rw [t1, hF (asg x)]
          have t2 := read_asg x
          rw [hl] at t2
          rw [t2])]
        exact tt_fT n p hp.1
      rw [et] at m
      have hm := Found.Pnp17.mem_of_InL p _ (inL_of_mem p _ m)
      rw [hp.2] at hm
      exact Bool.noConfusion hm

end Found.Pnp193

#print axioms Found.Pnp193.len_mapT
#print axioms Found.Pnp193.mem_mapT
#print axioms Found.Pnp193.two_mul''
#print axioms Found.Pnp193.K_le
#print axioms Found.Pnp193.pw_bound
#print axioms Found.Pnp193.key
#print axioms Found.Pnp193.cnd_true
#print axioms Found.Pnp193.n_pos
#print axioms Found.Pnp193.blk_size
#print axioms Found.Pnp193.tabs_size
#print axioms Found.Pnp193.pow2_pos'
#print axioms Found.Pnp193.tabs_lt
#print axioms Found.Pnp193.mem_blk
#print axioms Found.Pnp193.mem_tabsC
#print axioms Found.Pnp193.tab_mem
#print axioms Found.Pnp193.inL_of_mem
#print axioms Found.Pnp193.mapB_congr_mem
#print axioms Found.Pnp193.pow2_eq
#print axioms Found.Pnp193.o2
