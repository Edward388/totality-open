/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 225. found/Pnp225 -- Andreev's function and fixing its table (O1 route).

    * rngFrom, blk m j = [j m, j m + m): the blocks; pv m w j k: the parities of k blocks;
    * andr k m: Andreev's function on k m + 2^k variables -- the table is read from the
      variables k m, ..., k m + 2^k - 1 and looked up (Pnp191.fT) at the block parities;
    * o2p: Shannon--Riordan (Pnp193.o2) with the table exposed;
    * dif, read_off, pv_congr: offsets, reading a table, parities depend only on block variables;
    * fix_table: fixing the table variables of a formula for andr to a table p gives a clean
      form G1 on the free list rng (k m) (Inv (k m)), lv G1 <= gates F + 1, computing
      fT k p (pv m z 0 k).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp224
import found.Pnp193

namespace Found.Pnp193

open Found.Pnp1 (Fm ev gates read)
open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Pnp192 (ttF)
open Found.Pnp191 (asg read_asg mapB tt fT tt_fT cut gates_cut ev_cut vars_cut VarsLt)

/-- O2 with the hard table exposed. -/
theorem o2p (n : Nat) : Exists fun p : List Bool => p.length = pow2 n /\ forall F : Fm,
    (forall a, ev a F = fT n p (read a 0 n)) -> pow2 n <= 4 * (n + 1) * (gates F + 1) := by
  cases Found.Pnp17.missing (pow2 n) (tabsC n (pow2 n)) (tabs_lt n) with
  | intro p hp =>
    refine Exists.intro p (And.intro hp.1 (fun F hF => ?_))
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

namespace Found.Pnp225

open Found.Pnp1 (Fm ev gates read)
open Found.Pnp9 (pow2)
open Found.Pnp191 (asg fT)
open Found.Pnp212 (G evG lv men nnf ev_nnf lv_nnf)
open Found.Pnp213 (cl sz cl_ev cl_lv cl_men cl_clean)
open Found.Pnp215 (cntL)
open Found.Pnp217 (rng len_rng cnt_rng_lt cnt_rng_le1)
open Found.Pnp218 (Nd Inv)
open Found.Pnp224 (Tg sbL sub val ev_sub lv_sub parL parL_same)

/-! ## Blocks and Andreev's function -/

def rngFrom (s : Nat) : Nat -> List Nat
  | 0 => []
  | n + 1 => s :: rngFrom (s + 1) n

def blk (m j : Nat) : List Nat := rngFrom (j * m) m

def pv (m : Nat) (w : Nat -> Bool) (j : Nat) : Nat -> List Bool
  | 0 => []
  | k + 1 => parL w (blk m j) :: pv m w (j + 1) k

/-- Andreev's function: k blocks of m bits, then a table of 2^k bits. -/
def andr (k m : Nat) (a : Nat -> Bool) : Bool := fT k (read a (k * m) (pow2 k)) (pv m a 0 k)

theorem mem_rngFrom (v : Nat) : forall (n s : Nat), v ∈ rngFrom s n -> s <= v /\ v < s + n
  | 0, _, h => by cases h
  | n + 1, s, h => by
    cases h with
    | head => exact And.intro (Nat.le_refl _) (Nat.lt_succ_of_le (Nat.le_add_right _ n))
    | tail _ h2 =>
      have t := mem_rngFrom v n (s + 1) h2
      refine And.intro (Nat.le_of_succ_le t.1) ?_
      have e : s + 1 + n = s + (n + 1) := by lib_nat
      rw [← e]
      exact t.2

theorem pv_congr (m : Nat) (w w' : Nat -> Bool) : forall (k j : Nat), (forall v, v < (j + k) * m -> w v = w' v) ->
    pv m w j k = pv m w' j k
  | 0, _, _ => rfl
  | k + 1, j, h => by
    show parL w (blk m j) :: pv m w (j + 1) k = parL w' (blk m j) :: pv m w' (j + 1) k
    have e : j + 1 + k = j + (k + 1) := by lib_nat
    rw [parL_same w w' (blk m j) (fun v hv => h v (by
          have t := (mem_rngFrom v m (j * m) hv).2
          have t2 : j * m + m <= (j + (k + 1)) * m := by
            have e2 : (j + (k + 1)) * m = j * m + m + k * m := by lib_nat
            rw [e2]; exact Nat.le_add_right _ _
          exact Nat.lt_of_lt_of_le t t2)),
      pv_congr m w w' k (j + 1) (fun v hv => h v (by rw [← e]; exact hv))]

/-! ## Offsets and reading the table -/

def dif : Nat -> Nat -> Nat
  | 0, j => j
  | _ + 1, 0 => 0
  | s + 1, j + 1 => dif s j

theorem dif_add : forall s i, dif s (s + i) = i
  | 0, i => by rw [Nat.zero_add]; rfl
  | s + 1, i => by
    rw [Nat.add_right_comm s 1 i]
    exact dif_add s i

theorem read_off (w : Nat -> Bool) : forall (p : List Bool) (s : Nat), (forall i, i < p.length -> w (s + i) = asg p i) ->
    read w s p.length = p
  | [], _, _ => rfl
  | b :: p, s, h => by
    show w s :: read w (s + 1) p.length = b :: p
    have h0 : w (s + 0) = asg (b :: p) 0 := h 0 (Nat.succ_le_succ (Nat.zero_le _))
    rw [read_off w p (s + 1) (fun i hi => by
      have t := h (i + 1) (Nat.succ_lt_succ hi)
      have e : s + (i + 1) = s + 1 + i := by lib_nat
      rw [e] at t
      exact t)]
    exact congrArg (fun x => x :: p) h0

theorem blt_add (s i : Nat) : Nat.blt (s + i) s = false := by
  cases e : Nat.blt (s + i) s with
  | false => rfl
  | true =>
    have t : s + i + 1 <= s := Nat.le_of_ble_eq_true e
    exact absurd (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right s i)) t) (Nat.lt_irrefl s)

/-! ## Fixing the table -/

def tau0 (n : Nat) (p : List Bool) (i : Nat) : Tg := cond (Nat.blt i n) (.v i true) (.c (asg p (dif n i)))

theorem men_sub (tau : Nat -> Tg) (j : Nat) : forall X : G, men j (sub tau X) = true ->
    Exists fun i => Exists fun f => tau i = .v j f
  | .lit i b, h => by
    have h' : men j (sbL (tau i) b) = true := h
    cases e : tau i with
    | v j' f =>
      rw [e] at h'
      have h2 : Nat.beq j' j = true := h'
      have jj : j' = j := Found.Pnp2.beq_eq j' j h2
      rw [jj] at e
      exact Exists.intro i (Exists.intro f e)
    | c x =>
      rw [e] at h'
      exact Bool.noConfusion h'
  | .cst _, h => Bool.noConfusion h
  | .and A B, h => by
    cases Found.Pnp212.or_true_cases _ _ h with
    | inl h1 => exact men_sub tau j A h1
    | inr h1 => exact men_sub tau j B h1
  | .or A B, h => by
    cases Found.Pnp212.or_true_cases _ _ h with
    | inl h1 => exact men_sub tau j A h1
    | inr h1 => exact men_sub tau j B h1

theorem tau0_v (n : Nat) (p : List Bool) (i j : Nat) (f : Bool) (h : tau0 n p i = .v j f) : j < n := by
  have h' : cond (Nat.blt i n) (Tg.v i true) (Tg.c (asg p (dif n i))) = Tg.v j f := h
  cases e : Nat.blt i n with
  | true =>
    rw [e] at h'
    cases h'
    exact Nat.le_of_ble_eq_true e
  | false =>
    rw [e] at h'
    cases h'

theorem val_lo (n : Nat) (p : List Bool) (z : Nat -> Bool) (v : Nat) (hv : v < n) : val (tau0 n p) z v = z v := by
  show (match cond (Nat.blt v n) (Tg.v v true) (Tg.c (asg p (dif n v))) with
    | .v j f => cond f (z j) (!(z j)) | .c x => x) = z v
  have hb : Nat.blt v n = true := Nat.ble_eq_true_of_le hv
  rw [hb]
  rfl

theorem val_hi (n : Nat) (p : List Bool) (z : Nat -> Bool) (i : Nat) : val (tau0 n p) z (n + i) = asg p i := by
  show (match cond (Nat.blt (n + i) n) (Tg.v (n + i) true) (Tg.c (asg p (dif n (n + i)))) with
    | .v j f => cond f (z j) (!(z j)) | .c x => x) = asg p i
  rw [blt_add, dif_add]
  rfl

theorem fix_table (k m : Nat) (F : Fm) (hF : forall a, ev a F = andr k m a) (p : List Bool) (hp : p.length = pow2 k) :
    Exists fun G1 : G => Inv (k * m) (G1, rng (k * m)) /\ lv G1 <= gates F + 1 /\
      forall z, evG z G1 = fT k p (pv m z 0 k) := by
  let X := sub (tau0 (k * m) p) (nnf true F)
  refine Exists.intro (cl (sz X) X) (And.intro ?_ (And.intro ?_ ?_))
  · refine And.intro (cl_clean (sz X) X (Nat.le_refl _)) (And.intro (len_rng _) (And.intro (fun j => cnt_rng_le1 _ j) ?_))
    intro j hj
    have h1 := cl_men (sz X) X j hj
    cases men_sub (tau0 (k * m) p) j (nnf true F) h1 with
    | intro i hi =>
      cases hi with
      | intro f hf => exact cnt_rng_lt j (k * m) (tau0_v (k * m) p i j f hf)
  · exact Nat.le_trans (cl_lv (sz X) X) (Nat.le_trans (lv_sub _ _) (lv_nnf F true))
  · intro z
    show evG z (cl (sz X) X) = _
    rw [cl_ev, ev_sub, ev_nnf]
    show ev (val (tau0 (k * m) p) z) F = fT k p (pv m z 0 k)
    rw [hF]
    show fT k (read (val (tau0 (k * m) p) z) (k * m) (pow2 k)) (pv m (val (tau0 (k * m) p) z) 0 k) = fT k p (pv m z 0 k)
    have hr : read (val (tau0 (k * m) p) z) (k * m) (pow2 k) = p := by
      rw [← hp]
      exact read_off _ p (k * m) (fun i _ => val_hi (k * m) p z i)
    have hpv : pv m (val (tau0 (k * m) p) z) 0 k = pv m z 0 k :=
      pv_congr m _ _ k 0 (fun v hv => by
        rw [Nat.zero_add] at hv
        exact val_lo (k * m) p z v hv)
    rw [hr, hpv]

end Found.Pnp225

#print axioms Found.Pnp193.o2p
#print axioms Found.Pnp225.mem_rngFrom
#print axioms Found.Pnp225.pv_congr
#print axioms Found.Pnp225.read_off
#print axioms Found.Pnp225.men_sub
#print axioms Found.Pnp225.fix_table
