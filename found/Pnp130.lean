/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 130. found/Pnp130 -- concrete parameters for the monotone real circuit bound
  (proof complexity ladder, step 2).

  For t >= 1 put s = (2t)^2, D = 2 s, b = c = D^(2(2t) + t), k = b + 1 and n = k b. Then
  s <= (2F)^2 forces t <= F, b^t = D^s D^(t t) and D <= b b, so Pnp129.mrc_bound with
  r = s and f = g = t gives, for every monotone real circuit C reading only off-diagonal edge
  variables that outputs 1 on every transversal k-clique and 0 on every b-colouring graph,
      D^(t t) <= 2 |C|.
  Since n <= D^(2 (2(2t) + t) + 1), this is |C| >= 2^(Omega((log n)^2 / (log log n)^2)).
  Proved: sq_lt, sq_floor, sq_floor1, le_two_mul, pow_add', pow_pow, key_exp, b_pow, branch2, mrc_lower.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp129

namespace Found.Pnp130

open Found.Pnp98 (mul_le_r add_mul' mul_add')
open Found.Pnp99 (mul_le_l' pow_pos' mul_assoc')
open Found.Pnp101 (cancel_r two_mul' add_cancel_l')
open Found.Pnp114 (mul_one')
open Found.Pnp115 (one_mul')
open Found.Pnp123 (InpOK offE)
open Found.Pnp124 (allSeq)
open Found.Pnp127 (xneg)
open Found.Pnp128 (xpos pow_le_exp)
open Found.Pnp113 (Gate outV)
open Found.Pnp109 (out)

theorem sq_lt (u v : Nat) (h : u + 1 <= v) : u * u < v * v := by
  have a : u * u <= (u + 1) * u := mul_le_r (Nat.le_succ u) u
  have b : (u + 1) * u + 1 <= (u + 1) * (u + 1) :=
    (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le u)) _ : (u + 1) * u + 1 <= (u + 1) * u + (u + 1))
  have c : (u + 1) * (u + 1) <= v * v := Nat.le_trans (mul_le_r h (u + 1)) (mul_le_l' h v)
  exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt a b) c

theorem sq_floor (t F : Nat) (h : (2 * t) * (2 * t) <= (2 * F) * (2 * F)) : t <= F := by
  cases Nat.lt_or_ge F t with
  | inr r => exact r
  | inl l =>
    have e : 2 * F + 1 <= 2 * t := Nat.le_trans (Nat.le_succ _) (mul_le_l' l 2)
    exact absurd (Nat.lt_of_lt_of_le (sq_lt _ _ e) h) (Nat.lt_irrefl _)

theorem sq_floor1 (u V : Nat) (h : u * u <= V * V) : u <= V := by
  cases Nat.lt_or_ge V u with
  | inr r => exact r
  | inl l => exact absurd (Nat.lt_of_lt_of_le (sq_lt _ _ l) h) (Nat.lt_irrefl _)

theorem le_two_mul (t : Nat) : t <= 2 * t :=
  Nat.le_trans (Nat.le_of_eq (one_mul' t).symm) (mul_le_r (Nat.le_succ 1) t)

theorem pow_add' (D a : Nat) : forall m, D ^ (a + m) = D ^ a * D ^ m
  | 0 => (mul_one' _).symm
  | m + 1 => by
    show D ^ (a + m) * D = D ^ a * (D ^ m * D)
    rw [pow_add' D a m, mul_assoc']

theorem pow_pow (D a : Nat) : forall t, (D ^ a) ^ t = D ^ (a * t)
  | 0 => rfl
  | t + 1 => by
    show (D ^ a) ^ t * D ^ a = D ^ (a * t + a)
    rw [pow_pow D a t, pow_add']

theorem key_exp (t : Nat) : (2 * (2 * t)) * t = (2 * t) * (2 * t) := by
  rw [mul_assoc' 2 (2 * t) t, mul_assoc' 2 t (2 * t), Nat.mul_comm (2 * t) t]

theorem b_pow (D t : Nat) : (D ^ (2 * (2 * t) + t)) ^ t = D ^ ((2 * t) * (2 * t)) * D ^ (t * t) := by
  rw [pow_pow, add_mul', pow_add', key_exp]

/-- The arithmetic of the positive branch: if 2 s <= bb then bb B <= s B + M bb gives B <= 2 M. -/
theorem branch2 (bb B s M : Nat) (hbb : 1 <= bb) (hD : 2 * s <= bb) (h : bb * B <= s * B + M * bb) :
    B <= 2 * M := by
  have h2 : bb * B + bb * B <= bb * B + 2 * (M * bb) := by
    rw [<- two_mul']
    refine Nat.le_trans (mul_le_l' h 2) ?_
    rw [mul_add']
    refine Nat.add_le_add_right ?_ _
    rw [<- mul_assoc']
    exact mul_le_r hD B
  have h3 : B * bb <= (2 * M) * bb := by
    rw [Nat.mul_comm B bb, mul_assoc']
    exact add_cancel_l' h2
  exact cancel_r hbb h3

def sP (t : Nat) : Nat := (2 * t) * (2 * t)
def DP (t : Nat) : Nat := 2 * sP t
def bP (t : Nat) : Nat := DP t ^ (2 * (2 * t) + t)

theorem one_le_two_t (t : Nat) (ht : 1 <= t) : 1 <= 2 * t :=
  Nat.le_trans ht (Nat.le_trans (Nat.le_of_eq (one_mul' t).symm) (mul_le_r (Nat.le_succ 1) t))

theorem two_le_s (t : Nat) (ht : 1 <= t) : 2 <= sP t := by
  have u := one_le_two_t t ht
  have a : 2 <= 2 * t := Nat.le_trans (Nat.le_of_eq (mul_one' 2).symm) (mul_le_l' ht 2)
  exact Nat.le_trans a (Nat.le_trans (Nat.le_of_eq (mul_one' (2 * t)).symm) (mul_le_l' u (2 * t)))

theorem one_le_D (t : Nat) (ht : 1 <= t) : 1 <= DP t :=
  Nat.le_trans (Nat.le_succ 1) (Nat.le_trans (two_le_s t ht) (Nat.le_trans (Nat.le_of_eq (one_mul' _).symm)
    (mul_le_r (Nat.le_succ 1) (sP t))))

theorem D_le_bb (t : Nat) (ht : 1 <= t) : DP t <= bP t * bP t := by
  have hD := one_le_D t ht
  have e1 : 1 <= 2 * (2 * t) + t := Nat.le_trans ht (Nat.le_add_left t _)
  have a : DP t <= bP t := by
    refine Nat.le_trans (Nat.le_of_eq (one_mul' (DP t)).symm) ?_
    exact pow_le_exp (DP t) hD 1 _ e1
  have hb : 1 <= bP t := pow_pos' hD _
  exact Nat.le_trans a (Nat.le_trans (Nat.le_of_eq (mul_one' (bP t)).symm) (mul_le_l' hb (bP t)))

/-- The size lower bound for monotone real circuits on the clique-colouring test inputs. -/
theorem mrc_lower (t : Nat) (ht : 1 <= t) (C : List Gate)
    (hC : InpOK (offE ((bP t + 1) * bP t)) C)
    (hP : forall sg, sg ∈ allSeq (bP t) (bP t + 1) ->
      out (outV (xpos ((bP t + 1) * bP t) (bP t) (bP t + 1) sg) C) = true)
    (hN : forall col, col ∈ allSeq (bP t) ((bP t + 1) * bP t) ->
      out (outV (xneg ((bP t + 1) * bP t) col) C) = false) :
    DP t ^ (t * t) <= 2 * C.length := by
  have hD := one_le_D t ht
  have hb : 1 <= bP t := pow_pos' hD _
  have hs := two_le_s t ht
  have bt : bP t ^ t = DP t ^ sP t * DP t ^ (t * t) := b_pow (DP t) t
  have hsP : 1 <= DP t ^ sP t := pow_pos' hD _
  cases Found.Pnp129.mrc_bound (bP t + 1) (bP t) (bP t) (sP t) (sP t) t t hb hb hs hs C hC hP hN
      (fun F h => sq_floor t F h) (fun V h => Nat.le_trans (le_two_mul t) (sq_floor1 (2 * t) V h)) with
  | inl h =>
    rw [bt] at h
    have h' : DP t ^ (t * t) * DP t ^ sP t <= C.length * DP t ^ sP t := by
      rw [Nat.mul_comm (DP t ^ (t * t))]
      exact h
    exact Nat.le_trans (cancel_r hsP h') (Nat.le_trans (Nat.le_of_eq (one_mul' _).symm) (mul_le_r (Nat.le_succ 1) _))
  | inr h =>
    have hbb : 1 <= bP t * bP t := Nat.le_trans hb (Nat.le_trans (Nat.le_of_eq (mul_one' (bP t)).symm) (mul_le_l' hb (bP t)))
    have b2 := branch2 (bP t * bP t) (bP t ^ t) (sP t) (C.length * (2 * sP t) ^ sP t) hbb (D_le_bb t ht) h
    rw [bt] at b2
    have h' : DP t ^ (t * t) * DP t ^ sP t <= (2 * C.length) * DP t ^ sP t := by
      rw [Nat.mul_comm (DP t ^ (t * t)), mul_assoc']
      exact b2
    exact cancel_r hsP h'

end Found.Pnp130

#print axioms Found.Pnp130.sq_lt
#print axioms Found.Pnp130.sq_floor
#print axioms Found.Pnp130.sq_floor1
#print axioms Found.Pnp130.le_two_mul
#print axioms Found.Pnp130.pow_add'
#print axioms Found.Pnp130.pow_pow
#print axioms Found.Pnp130.key_exp
#print axioms Found.Pnp130.b_pow
#print axioms Found.Pnp130.branch2
#print axioms Found.Pnp130.one_le_two_t
#print axioms Found.Pnp130.two_le_s
#print axioms Found.Pnp130.one_le_D
#print axioms Found.Pnp130.D_le_bb
#print axioms Found.Pnp130.mrc_lower
