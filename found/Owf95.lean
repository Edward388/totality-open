/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 95. found/Owf95 -- the flattening window: with the rounded surprise
  g(u) = clog(pcB(u)^R) of a block (pcB^R <= 2^g <= 2 pcB^R), the block sum B(w) = g(w_1) + ... +
  g(w_t) controls the product of the block preimage counts:
      B(w) <= R T          gives  prod_i pcB(w_i) <= 2^T,
      R T + t <= B(w)      gives  2^T <= prod_i pcB(w_i)        (blocks of length K).
  With Chebyshev (piece 90) the sum B lies in a window of width ~ sqrt(t) around its mean for
  most w, so the t-fold source is flat up to a factor 2^((window + t)/R).

    * one_pow', mul_pow', pow_lt, pow_root, pow2_mul, pow2_le, one_le_pow: power arithmetic;
    * bprod_pow, bprod_mono, bprod_mono_len, pow2_bsum, bprod_two: block products;
    * pcB_pos, gR: positivity and the rounded surprise;
    * up_win, lo_win: the two sides of the window.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf94

namespace Found.Owf95

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf9 (sumL_mono)
open Found.Owf10 (sumL_bv)
open Found.Owf37 (tk dp len_tk len_dp)
open Found.Owf73 (clog clog_up clog_dn)
open Found.Owf83 (bl bsum bprod)
open Found.Owf94 (pcB)

theorem one_pow' : forall R : Nat, (1 : Nat) ^ R = 1
  | 0 => rfl
  | R + 1 => by
    show 1 ^ R * 1 = 1
    rw [Nat.mul_one, one_pow' R]

theorem mul_pow' (a b : Nat) : forall R : Nat, (a * b) ^ R = a ^ R * b ^ R
  | 0 => rfl
  | R + 1 => by
    show (a * b) ^ R * (a * b) = a ^ R * a * (b ^ R * b)
    rw [mul_pow' a b R]
    generalize a ^ R = A
    generalize b ^ R = B
    lib_nat

theorem lt_mul_pos (x y a : Nat) (h : x < y) (ha : 1 <= a) : x * a < y * a := by
  have h1 : (x + 1) * a <= y * a := Nat.mul_le_mul_right a h
  rw [Found.Owf3.add_mul', Nat.one_mul] at h1
  exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self (x * a)) (Nat.add_le_add_left ha (x * a))) h1

theorem pow_lt (a b : Nat) (h : b < a) : forall k : Nat, b ^ (k + 1) < a ^ (k + 1)
  | 0 => by
    show 1 * b < 1 * a
    rw [Nat.one_mul, Nat.one_mul]
    exact h
  | k + 1 => by
    show b ^ (k + 1) * b < a ^ (k + 1) * a
    have ha : 1 <= a := Nat.lt_of_le_of_lt (Nat.zero_le b) h
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt h)) (lt_mul_pos _ _ a (pow_lt a b h k) ha)

theorem pow_root (a b R : Nat) (hR : 1 <= R) (h : a ^ R <= b ^ R) : a <= b := by
  cases Nat.lt_or_ge b a with
  | inr hge => exact hge
  | inl hlt =>
    exfalso
    have ⟨k, hk⟩ := Found.Owf10.exists_add 1 R hR
    rw [← hk, Nat.add_comm] at h
    exact Nat.not_succ_le_self _ (Nat.le_trans (pow_lt a b hlt k) h)

theorem pow2_mul (T : Nat) : forall R, pow2 (R * T) = pow2 T ^ R
  | 0 => by
    show pow2 (0 * T) = 1
    rw [Nat.zero_mul]
    rfl
  | R + 1 => by
    show pow2 ((R + 1) * T) = pow2 T ^ R * pow2 T
    rw [Found.Owf3.add_mul', Nat.one_mul, Found.Owf5.pow2_add, pow2_mul T R]

theorem pow2_le (i j : Nat) (h : i <= j) : pow2 i <= pow2 j := by
  have ⟨d, hd⟩ := Found.Owf10.exists_add i j h
  rw [← hd, Found.Owf5.pow2_add]
  exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ (Found.Owf1.pow2_pos d))

theorem one_le_pow (c : Nat) (hc : 1 <= c) : forall R : Nat, 1 <= c ^ R
  | 0 => Nat.le_refl 1
  | R + 1 => by
    show 1 <= c ^ R * c
    exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one 1).symm) (Nat.mul_le_mul (one_le_pow c hc R) hc)

theorem bprod_pow (K : Nat) (h : List Bool -> Nat) (R : Nat) :
    forall t w, (bprod K h t w) ^ R = bprod K (fun u => (h u) ^ R) t w
  | 0, _ => one_pow' R
  | t + 1, w => by
    show (h (tk K w) * bprod K h t (dp K w)) ^ R = h (tk K w) ^ R * bprod K (fun u => (h u) ^ R) t (dp K w)
    rw [mul_pow', bprod_pow K h R t (dp K w)]

theorem bprod_mono (K : Nat) (h h' : List Bool -> Nat) (hle : forall u, h u <= h' u) :
    forall t w, bprod K h t w <= bprod K h' t w
  | 0, _ => Nat.le_refl 1
  | t + 1, w => Nat.mul_le_mul (hle _) (bprod_mono K h h' hle t (dp K w))

theorem bprod_mono_len (K : Nat) (h h' : List Bool -> Nat) (hle : forall u, u.length = K -> h u <= h' u) :
    forall t w, w.length = bl K t -> bprod K h t w <= bprod K h' t w
  | 0, _, _ => Nat.le_refl 1
  | t + 1, w, hw => Nat.mul_le_mul (hle _ (len_tk K (bl K t) w hw))
      (bprod_mono_len K h h' hle t (dp K w) (len_dp K (bl K t) w hw))

theorem pow2_bsum (K : Nat) (g : List Bool -> Nat) :
    forall t w, pow2 (bsum K g t w) = bprod K (fun u => pow2 (g u)) t w
  | 0, _ => rfl
  | t + 1, w => by
    show pow2 (g (tk K w) + bsum K g t (dp K w)) = pow2 (g (tk K w)) * bprod K (fun u => pow2 (g u)) t (dp K w)
    rw [Found.Owf5.pow2_add, pow2_bsum K g t (dp K w)]

theorem bprod_two (K : Nat) (h : List Bool -> Nat) :
    forall t w, bprod K (fun u => 2 * h u) t w = pow2 t * bprod K h t w
  | 0, _ => rfl
  | t + 1, w => by
    show 2 * h (tk K w) * bprod K (fun u => 2 * h u) t (dp K w) = pow2 (t + 1) * (h (tk K w) * bprod K h t (dp K w))
    rw [bprod_two K h t (dp K w), Found.Owf5.pow2_add t 1]
    have e : pow2 1 = 2 := rfl
    rw [e]
    generalize h (tk K w) = A
    generalize bprod K h t (dp K w) = B
    generalize pow2 t = P
    lib_nat

theorem pcB_pos (G : List Bool -> List Bool) (K : Nat) (u : List Bool) (hu : u.length = K) : 1 <= pcB G K u := by
  have h1 := Found.Owf2.count_one K u hu
  have h2 : count (fun y => beqL y u) (allBits K) <= pcB G K u := by
    show count (fun y => beqL y u) (allBits K) <= count (fun y => beqL (G y) (G u)) (allBits K)
    rw [← sumL_bv, ← sumL_bv]
    refine sumL_mono _ _ _ (fun y _ => ?_)
    cases e : beqL y u with
    | false => exact Nat.zero_le _
    | true =>
      rw [Found.Owf2.beqL_eq y u e, Found.Owf2.beqL_refl]
      exact Nat.le_refl _
  rw [h1] at h2
  exact h2

/-- The rounded surprise of a block. -/
def gR (G : List Bool -> List Bool) (K R : Nat) (u : List Bool) : Nat := clog ((pcB G K u) ^ R)

/-- The upper side of the window. -/
theorem up_win (G : List Bool -> List Bool) (K R T t : Nat) (w : List Bool) (hR : 1 <= R)
    (hs : bsum K (gR G K R) t w <= R * T) : bprod K (pcB G K) t w <= pow2 T := by
  refine pow_root _ _ R hR ?_
  rw [bprod_pow, ← pow2_mul]
  refine Nat.le_trans (bprod_mono K _ (fun u => pow2 (gR G K R u)) (fun u => clog_up _) t w) ?_
  rw [← pow2_bsum]
  exact pow2_le _ _ hs

/-- The lower side of the window. -/
theorem lo_win (G : List Bool -> List Bool) (K R T t : Nat) (w : List Bool) (hw : w.length = bl K t) (hR : 1 <= R)
    (hs : R * T + t <= bsum K (gR G K R) t w) : pow2 T <= bprod K (pcB G K) t w := by
  refine pow_root _ _ R hR ?_
  have h1 : pow2 (R * T + t) <= pow2 t * bprod K (pcB G K) t w ^ R := by
    refine Nat.le_trans (pow2_le _ _ hs) ?_
    rw [pow2_bsum, bprod_pow, ← bprod_two]
    refine bprod_mono_len K _ _ (fun u hu => ?_) t w hw
    have hp := one_le_pow _ (pcB_pos G K u hu) R
    refine Nat.le_trans (clog_dn _ hp) (Nat.le_of_eq ?_)
    generalize pcB G K u ^ R = c
    lib_nat
  rw [Found.Owf5.pow2_add, pow2_mul, Nat.mul_comm (pow2 T ^ R) (pow2 t)] at h1
  exact Found.Owf10.mul_cancel_le (pow2 t) _ _ (Found.Owf1.pow2_pos t) h1

end Found.Owf95

#print axioms Found.Owf95.one_pow'
#print axioms Found.Owf95.mul_pow'
#print axioms Found.Owf95.lt_mul_pos
#print axioms Found.Owf95.pow_lt
#print axioms Found.Owf95.pow_root
#print axioms Found.Owf95.pow2_mul
#print axioms Found.Owf95.pow2_le
#print axioms Found.Owf95.one_le_pow
#print axioms Found.Owf95.bprod_pow
#print axioms Found.Owf95.bprod_mono
#print axioms Found.Owf95.bprod_mono_len
#print axioms Found.Owf95.pow2_bsum
#print axioms Found.Owf95.bprod_two
#print axioms Found.Owf95.pcB_pos
#print axioms Found.Owf95.up_win
#print axioms Found.Owf95.lo_win
