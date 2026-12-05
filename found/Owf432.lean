/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 432. found/Owf432 -- the parameters of one layer
  (T332, Liu--Pass forward for general one-way functions, B6-f 15).

  For the chosen layer jn (12 <= jn, 2^n <= (n + 1) #layer) with no heavy fibre
  (2^jn (cH(n) + 2) <= 2^n, cH = 2^15 (x + 2)), take m = jn - 12, G = 26 + lgC n, so
  K = m + G = jn + 14 + lgC n, and d = n + 1 - K.  Then
    * mG: m + G = jn + 14 + lgC n;  K_le: K <= n;
    * K_pw: 2^K <= cH(n) 2^jn (the condition of Owf394.step_hyb with dP = cH);
    * Kd, split_n, pow_n: K + d = n + 1, (n+1) n = K n + d n, 2^n 2 = 2^K 2^d;
    * Kl_ok: 2^d 2^(jn+1) 2^12 <= #layer;
    * P_ok: 16 2^n 2^((n+1) n + lgC n + r1) <= E #layer R when 16 (n+1) 2^lgC n <= E.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf431

namespace Found.Owf432

open Found.Pnp3 (PE pe)
open Found.Pnp9 (pow2)
open Found.Owf123 (lgC)
open Found.Owf416 (Rv)

def cH : PE := .mul (.c (pow2 15)) (.add .x (.c 2))

def mP (jn : Nat) : Nat := jn - 12

def GP (n : Nat) : Nat := 26 + lgC n

theorem mG (n jn : Nat) (h12 : 12 <= jn) : mP jn + GP n = jn + 14 + lgC n := by
  have e := Found.Owf379.sub_ok 12 jn h12
  unfold mP GP
  generalize jn - 12 = t at e
  rw [<- e]
  generalize lgC n = c
  lib_nat

theorem pw14 (n : Nat) : pow2 14 * pow2 (lgC n) <= pe cH n := by
  have h := Found.Owf123.dl_le n
  have h2 : pow2 (lgC n) <= 2 * (n + 2) := by
    refine Found.Pnp101.cancel_r (Nat.le_succ 1) (Nat.le_trans (Nat.le_of_eq (Nat.mul_comm _ 2)) (Nat.le_trans h ?_))
    exact Nat.le_of_eq (by generalize n + 2 = a; lib_nat)
  show pow2 14 * pow2 (lgC n) <= pow2 15 * (n + 2)
  refine Nat.le_trans (Nat.mul_le_mul_left _ h2) (Nat.le_of_eq ?_)
  show pow2 14 * (2 * (n + 2)) = (pow2 14 + pow2 14) * (n + 2)
  generalize pow2 14 = a
  generalize n + 2 = b
  lib_nat

theorem K_pw (n jn : Nat) : pow2 (jn + 14 + lgC n) <= pe cH n * pow2 jn := by
  rw [Found.Owf5.pow2_add, Found.Owf5.pow2_add, Found.Owf10.mul_assoc', Nat.mul_comm (pe cH n)]
  exact Nat.mul_le_mul_left _ (pw14 n)

theorem K_le (n jn : Nat) (hhigh : pow2 jn * (pe cH n + 2) <= pow2 n) : jn + 14 + lgC n <= n := by
  refine Found.Owf431.pow2_le_inv _ _ (Nat.le_trans (K_pw n jn) (Nat.le_trans ?_ hhigh))
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)

theorem Kd (n K : Nat) (hK : K <= n) : K + (n + 1 - K) = n + 1 :=
  Found.Owf379.sub_ok K (n + 1) (Nat.le_trans hK (Nat.le_succ n))

theorem split_n (n K d : Nat) (h : K + d = n + 1) : (n + 1) * n = K * n + d * n := by
  rw [<- h, Found.Owf3.add_mul']

theorem pow_n (n K d : Nat) (h : K + d = n + 1) : pow2 n * 2 = pow2 K * pow2 d := by
  rw [<- Found.Owf5.pow2_add, h]
  show pow2 n * 2 = pow2 n + pow2 n
  generalize pow2 n = a
  lib_nat

theorem Kl_ok (n jn d cnt : Nat) (hKd : (jn + 14 + lgC n) + d = n + 1)
    (hc : pow2 n <= (n + 1) * cnt) : pow2 d * pow2 (jn + 1) * pow2 (2 * 6) <= cnt := by
  have he : d + (jn + 1) + 12 + lgC n = n := by
    have : d + (jn + 1) + 12 + lgC n + 1 = n + 1 := by
      rw [<- hKd]
      generalize lgC n = c
      lib_nat
    exact Nat.succ.inj this
  have hX0 : pow2 (d + (jn + 1) + 12 + lgC n) = pow2 d * pow2 (jn + 1) * pow2 12 * pow2 (lgC n) := by
    rw [Found.Owf5.pow2_add, Found.Owf5.pow2_add, Found.Owf5.pow2_add]
  have hX : pow2 d * pow2 (jn + 1) * pow2 12 * pow2 (lgC n) = pow2 n := hX0.symm.trans (congrArg pow2 he)
  have hl : n + 1 <= pow2 (lgC n) := Nat.le_of_lt (Found.Owf123.lgC_big n)
  show pow2 d * pow2 (jn + 1) * pow2 12 <= cnt
  refine Found.Pnp101.cancel_r (Found.Owf1.pow2_pos (lgC n)) ?_
  rw [hX]
  exact Nat.le_trans hc (Nat.le_trans (Nat.mul_le_mul_right cnt hl) (Nat.le_of_eq (Nat.mul_comm _ _)))

theorem R_eq (n m G d r1 : Nat) (hs : (n + 1) * n = (m + G) * n + d * n) :
    Rv n m G d r1 = pow2 ((n + 1) * n + r1) := by
  unfold Rv
  rw [hs, Found.Owf3.add_mul', Found.Owf5.pow2_add, Found.Owf5.pow2_add, Found.Owf5.pow2_add]
  generalize pow2 (m * n) = a
  generalize pow2 (G * n) = b
  generalize pow2 (d * n) = c
  generalize pow2 r1 = e
  lib_nat

theorem P_ok (n m G d r1 E cnt : Nat) (hs : (n + 1) * n = (m + G) * n + d * n)
    (hc : pow2 n <= (n + 1) * cnt) (hE : 16 * (n + 1) * pow2 (lgC n) <= E) :
    16 * (pow2 n * pow2 ((n + 1) * n + (lgC n + r1))) <= E * (cnt * Rv n m G d r1) := by
  rw [R_eq n m G d r1 hs]
  have e1 : (n + 1) * n + (lgC n + r1) = lgC n + ((n + 1) * n + r1) := by
    generalize (n + 1) * n = a
    generalize lgC n = c
    lib_nat
  rw [e1, Found.Owf5.pow2_add]
  generalize pow2 ((n + 1) * n + r1) = R
  generalize hL : pow2 (lgC n) = P at hE
  have h1 : 16 * (pow2 n * (P * R)) <= 16 * ((n + 1) * cnt * (P * R)) :=
    Nat.mul_le_mul_left 16 (Nat.mul_le_mul_right _ hc)
  refine Nat.le_trans h1 (Nat.le_trans (Nat.le_of_eq ?_) (Nat.mul_le_mul_right (cnt * R) hE))
  lib_nat

end Found.Owf432

#print axioms Found.Owf432.mG
#print axioms Found.Owf432.pw14
#print axioms Found.Owf432.K_pw
#print axioms Found.Owf432.K_le
#print axioms Found.Owf432.Kd
#print axioms Found.Owf432.split_n
#print axioms Found.Owf432.pow_n
#print axioms Found.Owf432.Kl_ok
#print axioms Found.Owf432.R_eq
#print axioms Found.Owf432.P_ok
