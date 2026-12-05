/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 227. found/Pnp227 -- Andreev's bound (O1 route; the known n^{2.5 - o(1)} lower
  bound for de Morgan formulas, through averaged Subbotovskaya shrinkage).

    * blsFrom, cntB_blk: the k blocks, each with all m variables free at the start;
    * andreev_gen: if F computes andr k m, q + (m + a) = k m and 2 k (m + a) <= (m + a) + m q,
      then for some E
        2^k <= 4 (k+1) (3 + E),   E^2 (k m)^3 <= 4 (gates F + 1)^2 q^3;
    * andreev: (2^k)^2 (k m)^3 <= 16 (k+1)^2 (18 (k m)^3 + 8 (gates F + 1)^2 q^3);
    * andreev_q: the same with q = 2 k^2 (the side condition then holds automatically): with
      m = 2^k and n = k 2^k + 2^k variables, gates F + 1 >= c n^{5/2} / log^{c'} n.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp226

namespace Found.Pnp227

open Found.Owf2 (bv)
open Found.Owf10 (exists_add)
open Found.Pnp1 (Fm ev gates read)
open Found.Pnp9 (pow2)
open Found.Pnp212 (G evG lv)
open Found.Pnp215 (cntL sumV add_cancel_r)
open Found.Pnp216 (cb mix cnt_of_mem)
open Found.Pnp217 (rng)
open Found.Pnp218 (Nd Inv lvl)
open Found.Pnp220 (memB cntB dead)
open Found.Pnp222 (good_node)
open Found.Pnp223 (lvl_sem)
open Found.Pnp225 (rngFrom blk andr mem_rngFrom fix_table)
open Found.Pnp226 (memB_mem to_table)

/-! ## Blocks are fully free at the start -/

theorem mem_rngFrom_of (i : Nat) : forall (m s : Nat), s <= i -> i < s + m -> i ∈ rngFrom s m
  | 0, s, h1, h2 => absurd (Nat.lt_of_le_of_lt h1 h2) (Nat.lt_irrefl s)
  | m + 1, s, h1, h2 => by
    show i ∈ s :: rngFrom (s + 1) m
    cases Nat.lt_or_ge s i with
    | inl hlt =>
      refine List.Mem.tail s (mem_rngFrom_of i m (s + 1) hlt ?_)
      have e : s + 1 + m = s + (m + 1) := by lib_nat
      rw [e]; exact h2
    | inr hge =>
      rw [Nat.le_antisymm hge h1]
      exact List.Mem.head _

theorem memB_of_mem (i : Nat) : forall B : List Nat, i ∈ B -> memB i B = true
  | [], h => by cases h
  | b :: B, h => by
    show (Nat.beq i b || memB i B) = true
    cases h with
    | head => exact Found.Pnp212.or_intro_l _ _ (Found.Pnp213.beq_self i)
    | tail _ h2 => exact Found.Pnp212.or_intro_r _ _ (memB_of_mem i B h2)

theorem memB_out (i s m : Nat) (h : (s <= i /\ i < s + m) -> False) : memB i (rngFrom s m) = false := by
  cases e : memB i (rngFrom s m) with
  | false => rfl
  | true => exact absurd (mem_rngFrom i m s (memB_mem i _ e)) h

theorem cnt_lo (s m : Nat) : forall t, t <= s -> sumV (fun i => bv (memB i (rngFrom s m))) (rng t) = 0
  | 0, _ => rfl
  | t + 1, h => by
    show bv (memB t (rngFrom s m)) + sumV (fun i => bv (memB i (rngFrom s m))) (rng t) = 0
    rw [memB_out t s m (fun hh => Nat.lt_irrefl t (Nat.lt_of_lt_of_le h hh.1)), cnt_lo s m t (Nat.le_of_succ_le h)]
    rfl

theorem cnt_mid (s m : Nat) : forall d, d <= m -> sumV (fun i => bv (memB i (rngFrom s m))) (rng (s + d)) = d
  | 0, _ => cnt_lo s m s (Nat.le_refl s)
  | d + 1, h => by
    show bv (memB (s + d) (rngFrom s m)) + sumV (fun i => bv (memB i (rngFrom s m))) (rng (s + d)) = d + 1
    rw [memB_of_mem (s + d) _ (mem_rngFrom_of (s + d) m s (Nat.le_add_right s d) (Nat.add_lt_add_left h s)),
      cnt_mid s m d (Nat.le_of_succ_le h)]
    show 1 + d = d + 1
    exact Nat.add_comm 1 d

theorem cnt_hi (s m : Nat) : forall e, sumV (fun i => bv (memB i (rngFrom s m))) (rng (s + m + e)) = m
  | 0 => cnt_mid s m m (Nat.le_refl m)
  | e + 1 => by
    show bv (memB (s + m + e) (rngFrom s m)) + sumV (fun i => bv (memB i (rngFrom s m))) (rng (s + m + e)) = m
    rw [memB_out (s + m + e) s m (fun hh => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hh.2 (Nat.le_add_right _ e))),
      cnt_hi s m e]
    exact Nat.zero_add m

theorem cntB_blk (k m j : Nat) (hj : j < k) : cntB (blk m j) (rng (k * m)) = m := by
  have t : j * m + m <= k * m := by
    have e : (j + 1) * m = j * m + m := by lib_nat
    rw [← e]
    exact Nat.mul_le_mul_right m hj
  cases exists_add _ _ t with
  | intro e he =>
    show sumV (fun i => bv (memB i (rngFrom (j * m) m))) (rng (k * m)) = m
    rw [← he]
    exact cnt_hi (j * m) m e

def blsFrom (m : Nat) (j : Nat) : Nat -> List (List Nat)
  | 0 => []
  | n + 1 => blk m j :: blsFrom m (j + 1) n

theorem len_bls (m : Nat) : forall n j, (blsFrom m j n).length = n
  | 0, _ => rfl
  | n + 1, j => congrArg (· + 1) (len_bls m n (j + 1))

theorem bls_mem (m : Nat) (B : List Nat) : forall n j, B ∈ blsFrom m j n ->
    Exists fun i => j <= i /\ i < j + n /\ B = blk m i
  | 0, _, h => by cases h
  | n + 1, j, h => by
    cases h with
    | head => exact Exists.intro j (And.intro (Nat.le_refl j) (And.intro (Nat.lt_of_lt_of_le (Nat.lt_succ_self j)
        (Nat.succ_le_succ (Nat.le_add_right j n))) rfl))
    | tail _ h2 =>
      cases bls_mem m B n (j + 1) h2 with
      | intro i hi =>
        have e : j + 1 + n = j + (n + 1) := by lib_nat
        exact Exists.intro i (And.intro (Nat.le_of_succ_le hi.1) (And.intro (by rw [← e]; exact hi.2.1) hi.2.2))

theorem mem_bls_of (m : Nat) : forall n j i, j <= i -> i < j + n -> blk m i ∈ blsFrom m j n
  | 0, j, i, h1, h2 => absurd (Nat.lt_of_le_of_lt h1 h2) (Nat.lt_irrefl j)
  | n + 1, j, i, h1, h2 => by
    show blk m i ∈ blk m j :: blsFrom m (j + 1) n
    cases Nat.lt_or_ge j i with
    | inl hlt =>
      have e : j + 1 + n = j + (n + 1) := by lib_nat
      exact List.Mem.tail _ (mem_bls_of m n (j + 1) i hlt (by rw [e]; exact h2))
    | inr hge =>
      rw [Nat.le_antisymm hge h1]
      exact List.Mem.head _

/-! ## Alive blocks -/

theorem sumV_pos (f : Nat -> Nat) : forall V : List Nat, 1 <= sumV f V -> Exists fun i => i ∈ V /\ 1 <= f i
  | [], h => absurd h (Nat.not_succ_le_zero 0)
  | v :: V, h => by
    have h' : 1 <= f v + sumV f V := h
    cases e : f v with
    | succ c => exact Exists.intro v (And.intro (List.Mem.head V) (by rw [e]; exact Nat.succ_le_succ (Nat.zero_le c)))
    | zero =>
      rw [e, Nat.zero_add] at h'
      cases sumV_pos f V h' with
      | intro i hi => exact Exists.intro i (And.intro (List.Mem.tail v hi.1) hi.2)

theorem alive (B : List Nat) (x : Nd) (h : dead B x = 0) : Exists fun i => 1 <= cntL i x.2 /\ i ∈ B := by
  have h' : bv (Nat.beq (cntB B x.2) 0) = 0 := h
  have c1 : 1 <= cntB B x.2 := by
    cases e : cntB B x.2 with
    | zero => rw [e] at h'; exact absurd h' (fun t => Nat.noConfusion t)
    | succ c => exact Nat.succ_le_succ (Nat.zero_le c)
  cases sumV_pos _ x.2 c1 with
  | intro i hi =>
    refine Exists.intro i (And.intro (cnt_of_mem i _ hi.1) (memB_mem i B ?_))
    cases e : memB i B with
    | true => rfl
    | false =>
      have t := hi.2
      rw [e] at t
      exact absurd t (Nat.not_succ_le_zero 0)

/-! ## Andreev's bound -/

theorem andreev_gen (k m q a : Nat) (F : Fm) (hF : forall x, ev x F = andr k m x) (hm : 1 <= m)
    (hq : q + (m + a) = k * m) (hk : k * 2 * (m + a) <= (m + a) + m * q) :
    Exists fun E => pow2 k <= 4 * (k + 1) * (3 + E) /\
      E * E * cb (k * m) <= 4 * ((gates F + 1) * (gates F + 1) * cb q) := by
  cases Found.Pnp193.o2p k with
  | intro p hp =>
    cases fix_table k m F hF p hp.1 with
    | intro G1 hG =>
      let e0 : Nd := (G1, rng (k * m))
      have hI : Inv (q + (m + a)) e0 := by rw [hq]; exact hG.1
      have hB : forall B, B ∈ blsFrom m 0 k -> cntB B e0.2 = m := fun B hb => by
        cases bls_mem m B k 0 hb with
        | intro i hi =>
          rw [hi.2.2]
          exact cntB_blk k m i (by have t := hi.2.1; rw [Nat.zero_add] at t; exact t)
      have hk' : (blsFrom m 0 k).length * 2 * (m + a) <= (m + a) + m * q := by rw [len_bls]; exact hk
      cases good_node e0 (blsFrom m 0 k) m a q hm hI hB hk' with
      | intro x hx =>
        cases hx.2.2.2 with
        | intro E hE =>
          have hxI : Found.Pnp213.Cl x.1 /\ x.2.length = q /\ (forall j, cntL j x.2 <= 1) /\
              (forall j, Found.Pnp212.men j x.1 = true -> cntL j x.2 = 1) := hx.2.1
          cases lvl_sem e0 (m + a) q hI x hx.1 with
          | intro b0 hb =>
            have hsem : forall z, evG z x.1 = Found.Pnp191.fT k p (Found.Pnp225.pv m (mix x.2 b0 z) 0 k) :=
              fun z => (hb z).trans (hG.2.2 _)
            have hal : forall j, j < k -> Exists fun i => 1 <= cntL i x.2 /\ i ∈ blk m j := fun j hj =>
              alive (blk m j) x (hx.2.2.1 (blk m j) (mem_bls_of m k 0 j (Nat.zero_le j) (by rw [Nat.zero_add]; exact hj)))
            cases to_table k m p x.1 x.2 b0 hsem hxI.2.2.1 hal with
            | intro H hH =>
              refine Exists.intro E (And.intro ?_ ?_)
              · have t := hp.2 H hH.1
                refine Nat.le_trans t (Nat.mul_le_mul_left _ ?_)
                have t2 : gates H + 1 <= 2 + E + 1 := Nat.succ_le_succ (Nat.le_trans hH.2 hE.1)
                exact Nat.le_trans t2 (Nat.le_of_eq (by lib_nat))
              · have t := hE.2
                rw [hq] at t
                refine Nat.le_trans t (Nat.mul_le_mul_left 4 ?_)
                have hl : lv G1 <= gates F + 1 := hG.2.1
                exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hl hl)

theorem six_le (E : Nat) : 6 * E <= 9 + E * E := by
  cases Nat.lt_or_ge E 3 with
  | inl h =>
    cases E with
    | zero => exact Nat.zero_le _
    | succ E1 =>
      cases E1 with
      | zero => exact Nat.le_of_ble_eq_true rfl
      | succ E2 =>
        cases E2 with
        | zero => exact Nat.le_of_ble_eq_true rfl
        | succ E3 => exact absurd h (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le E3)))))
  | inr h =>
    cases exists_add 3 E h with
    | intro d hd =>
      rw [← hd]
      have e : 9 + (3 + d) * (3 + d) = 6 * (3 + d) + d * d := by lib_nat
      rw [e]
      exact Nat.le_add_right _ _

theorem sq_e (E : Nat) : (3 + E) * (3 + E) = 9 + 6 * E + E * E := by lib_nat
theorem sq_e2 (E : Nat) : 18 + 2 * (E * E) = 9 + (9 + E * E) + E * E := by lib_nat
theorem sq_k (K E : Nat) : 4 * K * (3 + E) * (4 * K * (3 + E)) = 16 * (K * K) * ((3 + E) * (3 + E)) := by lib_nat
theorem sq_n (C X N3 : Nat) : C * (18 + 2 * X) * N3 = C * (18 * N3 + 2 * (X * N3)) := by lib_nat
theorem sq_r (R : Nat) : 2 * (4 * R) = 8 * R := by lib_nat

theorem arith (P K E N3 R : Nat) (h1 : P <= 4 * K * (3 + E)) (h2 : E * E * N3 <= 4 * R) :
    P * P * N3 <= 16 * (K * K) * (18 * N3 + 8 * R) := by
  have t1 := Nat.mul_le_mul h1 h1
  have t2 : (3 + E) * (3 + E) <= 18 + 2 * (E * E) := by
    rw [sq_e, sq_e2]
    exact Nat.add_le_add_right (Nat.add_le_add_left (six_le E) 9) _
  rw [sq_k] at t1
  have t3 := Nat.le_trans t1 (Nat.mul_le_mul_left (16 * (K * K)) t2)
  have t4 := Nat.mul_le_mul_right N3 t3
  rw [sq_n] at t4
  refine Nat.le_trans t4 (Nat.mul_le_mul_left _ (Nat.add_le_add_left ?_ _))
  rw [← sq_r]
  exact Nat.mul_le_mul_left 2 h2

/-- Andreev's bound, in one inequality. -/
theorem andreev (k m q a : Nat) (F : Fm) (hF : forall x, ev x F = andr k m x) (hm : 1 <= m)
    (hq : q + (m + a) = k * m) (hk : k * 2 * (m + a) <= (m + a) + m * q) :
    pow2 k * pow2 k * cb (k * m) <=
      16 * ((k + 1) * (k + 1)) * (18 * cb (k * m) + 8 * ((gates F + 1) * (gates F + 1) * cb q)) := by
  cases andreev_gen k m q a F hF hm hq hk with
  | intro E hE => exact arith _ _ E _ _ hE.1 hE.2

/-- Andreev's bound with q = 2 k^2 free variables left. -/
theorem andreev_q (k m a : Nat) (F : Fm) (hF : forall x, ev x F = andr k m x) (hm : 1 <= m)
    (hq : 2 * k * k + (m + a) = k * m) :
    pow2 k * pow2 k * cb (k * m) <=
      16 * ((k + 1) * (k + 1)) * (18 * cb (k * m) + 8 * ((gates F + 1) * (gates F + 1) * cb (2 * k * k))) := by
  refine andreev k m (2 * k * k) a F hF hm hq ?_
  have t : m + a <= k * m := by rw [← hq]; exact Nat.le_add_left _ _
  have t2 := Nat.mul_le_mul_left (k * 2) t
  have e : k * 2 * (k * m) = m * (2 * k * k) := by lib_nat
  rw [e] at t2
  exact Nat.le_trans t2 (Nat.le_add_left _ _)

end Found.Pnp227

#print axioms Found.Pnp227.cntB_blk
#print axioms Found.Pnp227.alive
#print axioms Found.Pnp227.andreev_gen
#print axioms Found.Pnp227.arith
#print axioms Found.Pnp227.andreev
#print axioms Found.Pnp227.andreev_q
