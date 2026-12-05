/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 414. found/Owf414 -- the arithmetic of the hybrid chain (T332, Liu--Pass forward
  for general one-way functions, B6 8).

  The three hybrid steps, as inequalities between atoms,
      (step_hyb)  A C PG (E'+E') <= hh0 (E'+E') + PG Bq,
      (hh0_stat)  hh0 PM PE <= PE C Y + C (H0 Kl M4),
      (uni_I0)    Y (PD PE) <= U (Kl PE) + W5,
  with X = PG PM PD, H0 M4 PD = R X, W5 = Kl R X and Bq = C C 2, give
      A X PE E' <= PE U Kl E' + 2 Kl R X E' + PE C X:
    * j1-j5: the identities;
    * chain_arith.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf413

namespace Found.Owf414

theorem j1 (hh0 E PG Bq PM PE PD : Nat) :
    (hh0 * (E + E) + PG * Bq) * (PM * PE * PD * PE) = hh0 * PM * PE * ((E + E) * PD * PE) + PG * PM * PD * Bq * PE * PE := by
  lib_nat

theorem j2 (C PE Y H0 Kl M4 E PD : Nat) :
    (PE * C * Y + C * (H0 * Kl * M4)) * ((E + E) * PD * PE) =
      C * PE * (E + E) * (Y * (PD * PE)) + C * (H0 * M4 * PD) * Kl * (E + E) * PE := by
  lib_nat

theorem j3 (A C PG E PM PE PD : Nat) :
    A * C * PG * (E + E) * (PM * PE * PD * PE) = A * (PG * PM * PD) * PE * E * (C * 2 * PE) := by
  lib_nat

theorem j4 (C PE E U Kl R X : Nat) :
    C * PE * (E + E) * (U * (Kl * PE) + Kl * R * X) + C * (R * X) * Kl * (E + E) * PE + X * (C * C * 2) * PE * PE =
      (PE * U * Kl * E + 2 * Kl * R * X * E + PE * C * X) * (C * 2 * PE) := by
  lib_nat

theorem chain_arith (A C PG E hh0 Bq PM PE PD Y H0 Kl M4 U W5 X R : Nat) (hC : 1 <= C) (hPE : 1 <= PE)
    (hSH : A * C * PG * (E + E) <= hh0 * (E + E) + PG * Bq)
    (hHS : hh0 * PM * PE <= PE * C * Y + C * (H0 * Kl * M4))
    (hUI : Y * (PD * PE) <= U * (Kl * PE) + W5)
    (hX : X = PG * PM * PD) (hR1 : H0 * M4 * PD = R * X) (hW5 : W5 = Kl * R * X) (hB : Bq = C * C * 2) :
    A * X * PE * E <= PE * U * Kl * E + 2 * Kl * R * X * E + PE * C * X := by
  have t1 := Nat.mul_le_mul_right (PM * PE * PD * PE) hSH
  rw [j1, j3] at t1
  have t2 := Nat.mul_le_mul_right ((E + E) * PD * PE) hHS
  rw [j2] at t2
  have t3 := Nat.mul_le_mul_left (C * PE * (E + E)) hUI
  have t4 : A * (PG * PM * PD) * PE * E * (C * 2 * PE) <=
      C * PE * (E + E) * (U * (Kl * PE) + W5) + C * (H0 * M4 * PD) * Kl * (E + E) * PE + PG * PM * PD * Bq * PE * PE :=
    Nat.le_trans t1 (Nat.add_le_add_right (Nat.le_trans t2 (Nat.add_le_add_right t3 _)) _)
  rw [<- hX, hR1, hW5, hB] at t4
  rw [j4] at t4
  have hM : 1 * 2 * 1 <= C * 2 * PE := Nat.mul_le_mul (Nat.mul_le_mul hC (Nat.le_refl 2)) hPE
  exact Found.Pnp101.cancel_r (Nat.le_trans (Nat.le_succ 1) hM) t4

end Found.Owf414

#print axioms Found.Owf414.j1
#print axioms Found.Owf414.j2
#print axioms Found.Owf414.j3
#print axioms Found.Owf414.j4
#print axioms Found.Owf414.chain_arith
