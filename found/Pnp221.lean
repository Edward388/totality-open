/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 221. found/Pnp221 -- a block survives a random restriction (O1 route, towards
  Andreev's bound).

    * ff_pos: ff (s + a) s >= 1;
    * ff_ratio: the falling-factorial ratio ff u r / ff n r is at most (u/n)^r:
        ff (r+a) r * (r+a+q)^r <= (r+a)^r * ff (r+a+q) r;
    * bern: Bernoulli's inequality u^m (u + m q) <= (u+q)^m u;
    * dead_frac: if a node has u + q free variables (no repetitions), a block B has r >= 1 of
      them free, and u >= r variables are fixed, then the nodes in which B is entirely fixed
      number at most a fraction u/(u + r q):
        dead_u * (u + r q) <= N_u * u.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp220

namespace Found.Pnp221

open Found.Owf10 (mul_cancel_le exists_add)
open Found.Pnp215 (cntL)
open Found.Pnp218 (Nd lvl sG)
open Found.Pnp220 (ff ff_zero ff_succ_k cntB dead dead_bound)

theorem pos_pow (a : Nat) (ha : 1 <= a) : forall j, 1 <= a ^ j
  | 0 => Nat.le_refl 1
  | j + 1 => by
    show 1 <= a ^ j * a
    have t := Nat.mul_le_mul (pos_pow a ha j) ha
    exact t

theorem ff_pos : forall s a, 1 <= ff (s + a) s
  | 0, a => by rw [ff_zero]; exact Nat.le_refl 1
  | s + 1, a => by
    rw [Nat.add_right_comm s 1 a]
    show 1 <= (s + a + 1) * ff (s + a) s
    exact Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le _)) (ff_pos s a)

theorem ff_ratio (q : Nat) : forall s a, ff (s + a) s * (s + a + q) ^ s <= (s + a) ^ s * ff (s + a + q) s
  | 0, a => by
    rw [ff_zero, ff_zero]
    exact Nat.le_refl _
  | s + 1, a => by
    have ih := ff_ratio q s (a + 1)
    have h1 : s + 1 + a = s + (a + 1) := by lib_nat
    have h2 : s + 1 + a + q = s + (a + q + 1) := by lib_nat
    have h3 : s + (a + 1) + q = s + (a + q + 1) := by lib_nat
    rw [h1, h3, ff_succ_k s (a + 1), ff_succ_k s (a + q + 1)]
    rw [h3] at ih
    show ff (s + (a + 1)) s * (a + 1) * ((s + (a + q + 1)) ^ s * (s + (a + q + 1))) <=
      (s + (a + 1)) ^ s * (s + (a + 1)) * (ff (s + (a + q + 1)) s * (a + q + 1))
    generalize ff (s + (a + 1)) s = X at ih ⊢
    generalize (s + (a + q + 1)) ^ s = P at ih ⊢
    generalize (s + (a + 1)) ^ s = Q at ih ⊢
    generalize ff (s + (a + q + 1)) s = Y at ih ⊢
    have h4 : (a + 1) * (s + (a + q + 1)) <= (s + (a + 1)) * (a + q + 1) := by
      have e : (s + (a + 1)) * (a + q + 1) = (a + 1) * (s + (a + q + 1)) + s * q := by lib_nat
      rw [e]
      exact Nat.le_add_right _ _
    have t := Nat.mul_le_mul ih h4
    have e1 : X * (a + 1) * (P * (s + (a + q + 1))) = X * P * ((a + 1) * (s + (a + q + 1))) := by lib_nat
    have e2 : Q * (s + (a + 1)) * (Y * (a + q + 1)) = Q * Y * ((s + (a + 1)) * (a + q + 1)) := by lib_nat
    rw [e1, e2]
    exact t

theorem bern (u q : Nat) : forall m, u ^ m * (u + m * q) <= (u + q) ^ m * u
  | 0 => by
    show 1 * (u + 0 * q) <= 1 * u
    exact Nat.le_of_eq (by lib_nat)
  | m + 1 => by
    have ih := bern u q m
    show u ^ m * u * (u + (m + 1) * q) <= (u + q) ^ m * (u + q) * u
    generalize u ^ m = A at ih ⊢
    generalize (u + q) ^ m = C at ih ⊢
    have t := Nat.mul_le_mul_right (u + q) ih
    have e1 : A * (u + m * q) * (u + q) = A * u * (u + (m + 1) * q) + A * (m * q * q) := by lib_nat
    have e2 : C * u * (u + q) = C * (u + q) * u := by lib_nat
    rw [e1, e2] at t
    exact Nat.le_trans (Nat.le_add_right _ _) t

/-- A block with r >= 1 free variables is entirely fixed after u >= r steps in at most a
    fraction u / (u + r q) of the nodes, q being the number of variables left free. -/
theorem dead_frac (B : List Nat) (e : Nd) (r a q : Nat) (hr : 1 <= r)
    (hn : forall j, cntL j e.2 <= 1) (hlen : e.2.length = r + a + q) (hB : cntB B e.2 = r) :
    sG (dead B) (lvl e (r + a)) * ((r + a) + r * q) <= sG (fun _ => 1) (lvl e (r + a)) * (r + a) := by
  have d0 := dead_bound B (r + a) e hn
  rw [hlen, hB] at d0
  generalize sG (dead B) (lvl e (r + a)) = D at d0 ⊢
  generalize sG (fun _ => 1) (lvl e (r + a)) = N at d0 ⊢
  have rt := ff_ratio q r a
  have fp := ff_pos r (a + q)
  have e0 : r + (a + q) = r + a + q := by lib_nat
  rw [e0] at fp
  have bn := bern (r + a) q r
  generalize ff (r + a) r = Fu at d0 rt
  generalize ff (r + a + q) r = Fn at d0 rt fp
  generalize (r + a + q) ^ r = P at rt bn
  have hpow : 1 <= (r + a) ^ r := pos_pow (r + a) (Nat.le_trans hr (Nat.le_add_right r a)) r
  generalize (r + a) ^ r = U at rt bn hpow
  -- D * P <= N * U
  have s1 : Fn * (D * P) <= Fn * (N * U) := by
    have t1 := Nat.mul_le_mul_right P d0
    have t2 := Nat.mul_le_mul_left N rt
    have e1 : D * Fn * P = Fn * (D * P) := by lib_nat
    have e2 : N * (U * Fn) = Fn * (N * U) := by lib_nat
    have e3 : N * Fu * P = N * (Fu * P) := by lib_nat
    rw [e1, e3] at t1
    rw [e2] at t2
    exact Nat.le_trans t1 t2
  have s2 := mul_cancel_le Fn _ _ fp s1
  -- U * (D * (u + r q)) <= U * (N * u)
  have s3 : U * (D * ((r + a) + r * q)) <= U * (N * (r + a)) := by
    have t1 := Nat.mul_le_mul_left D bn
    have t2 := Nat.mul_le_mul_right (r + a) s2
    have e1 : D * (U * (r + a + r * q)) = U * (D * (r + a + r * q)) := by lib_nat
    have e2 : D * (P * (r + a)) = D * P * (r + a) := by lib_nat
    have e3 : N * U * (r + a) = U * (N * (r + a)) := by lib_nat
    rw [e1, e2] at t1
    rw [e3] at t2
    exact Nat.le_trans t1 t2
  exact mul_cancel_le U _ _ hpow s3

end Found.Pnp221

#print axioms Found.Pnp221.pos_pow
#print axioms Found.Pnp221.ff_pos
#print axioms Found.Pnp221.ff_ratio
#print axioms Found.Pnp221.bern
#print axioms Found.Pnp221.dead_frac
