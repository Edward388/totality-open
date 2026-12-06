/-
  lang/FinHasse — T43, cycle 97: the Hasse invariant of y² = x³ − x over every finite field with q ≡ 1 (mod 4).

  For an FF with h = (q − 1)/2 = 2k + 2:
    psF, ps_low, ps_top, ps_high   Σ_x x^e = 0 (1 ≤ e ≤ q − 2), −1 (e = q − 1), 0 (q ≤ e ≤ 2q − 3)    (FinPowerSum)
    TF, T_cons, T_zero, T_skip, skip_many   one binomial coefficient at a time (port of HasseCM)
    fin_hasse      Σ_x (x³ − x)^h = −C(h, h/2)·(−1)^(h/2)          in the field
  So the Frobenius trace over 𝔽_q is ≡ ±C((q−1)/2, (q−1)/4) (mod p) for every q ≡ 1 (mod 4) — for 𝔽_{p²} this is the step
  towards a(𝔽_{p²}) ≢ 0 (mod p) at split primes (ordinarity), with Lucas' theorem next.

  Lean 4 core only, proofs by hand (lib_nat), no axioms.
-/
import W1.lang.FinPowerSum
import W1.lang.HasseCM

namespace FinHasse

open FTAChain YMChain Frobenius FinField HasseCM

variable {R : Type} [DecidableEq R] (F : FF R)

def psF (e : Nat) : R := sumK F.K (fun x => pw F.K x e) F.els

theorem two_h (k : Nat) (hk : F.h = 2 * k + 2) : 2 * F.h = 2 * (2 * k + 1) + 1 + 1 := by rw [hk]; lib_nat

theorem ps_low (k : Nat) (hk : F.h = 2 * k + 2) (e : Nat) (h1 : 1 ≤ e) (h2 : e ≤ 2 * (2 * k + 1) + 1) : psF F e = F.K.zero := by
  cases e with
  | zero => exact absurd h1 (Nat.not_succ_le_zero 0)
  | succ e' => exact FinPowerSum.ps_zero_ff F e' (by rw [two_h F k hk]; exact Nat.succ_le_succ h2)

theorem ps_top (k : Nat) (hk : F.h = 2 * k + 2) : psF F (2 * (2 * k + 1) + 1 + 1) = F.K.neg F.K.one := by
  rw [← two_h F k hk]; exact FinPowerSum.ps_top_ff F

theorem ps_high (k : Nat) (hk : F.h = 2 * k + 2) (r : Nat) (h1 : 1 ≤ r) (h2 : r ≤ 2 * (2 * k + 1) + 1) :
    psF F (2 * (2 * k + 1) + 1 + 1 + r) = F.K.zero := by
  have e : psF F (2 * (2 * k + 1) + 1 + 1 + r) = psF F r := sumK_ext F.K _ _ (fun x => by
    show pw F.K x (2 * (2 * k + 1) + 1 + 1 + r) = pw F.K x r
    by_cases hx : x = F.K.zero
    · rw [hx]
      cases r with
      | zero => exact absurd h1 (Nat.not_succ_le_zero 0)
      | succ r' => rw [pw_zero_succ, ← Nat.add_assoc, pw_zero_succ]
    · rw [pw_add' F.K x _ r, ← two_h F k hk, FinCyclic.fermat_ff F x hx, F.K.one_mul]) _
  rw [e]
  exact ps_low F k hk r h1 h2

theorem sumK_zero' {A : Type} : ∀ l : List A, sumK F.K (fun _ => F.K.zero) l = F.K.zero
  | [] => rfl
  | _ :: l => by
    show F.K.add F.K.zero (sumK F.K (fun _ => F.K.zero) l) = F.K.zero
    rw [sumK_zero' l, F.K.zero_add]

def evsF (x : R) (cs : List Nat) : R := ev F.K (F.K.mul x x) (F.K.neg F.K.one) cs

def TF (e : Nat) (cs : List Nat) : R :=
  sumK F.K (fun x => F.K.mul (pw F.K x e) (evsF F x cs)) F.els

theorem T_cons (e c : Nat) (cs : List Nat) :
    TF F e (c :: cs) = F.K.add (F.K.mul (nsm F.K c (pw F.K (F.K.neg F.K.one) cs.length)) (psF F e)) (TF F (e + 2) cs) := by
  have pt : ∀ x : R, F.K.mul (pw F.K x e) (evsF F x (c :: cs))
      = F.K.add (F.K.mul (nsm F.K c (pw F.K (F.K.neg F.K.one) cs.length)) (pw F.K x e)) (F.K.mul (pw F.K x (e + 2)) (evsF F x cs)) :=
    fun x => by
      show F.K.mul (pw F.K x e) (F.K.add (nsm F.K c (pw F.K (F.K.neg F.K.one) cs.length)) (F.K.mul (F.K.mul x x) (evsF F x cs))) = _
      rw [F.K.distrib, F.K.mul_comm (pw F.K x e) (nsm F.K c _)]
      show _ = F.K.add _ (F.K.mul (F.K.mul (F.K.mul (pw F.K x e) x) x) (evsF F x cs))
      rw [F.K.mul_assoc (F.K.mul (pw F.K x e) x) x, F.K.mul_assoc (pw F.K x e) x, ← F.K.mul_assoc x x]
  show sumK F.K _ _ = _
  rw [sumK_ext F.K _ _ pt, sumK_add, ← mul_sumK]
  rfl

theorem idx2' (e i : Nat) : e + 2 + 2 * i = e + 2 * (i + 1) := by
  rw [Nat.add_assoc, Nat.add_comm 2 (2 * i)]
  rfl

theorem T_nil (e : Nat) : TF F e [] = F.K.zero := by
  show sumK F.K (fun x => F.K.mul (pw F.K x e) F.K.zero) _ = _
  rw [sumK_ext F.K _ (fun _ => F.K.zero) (fun x => DetChain.mul_zero F.K _), sumK_zero' F]

theorem T_zero : ∀ (cs : List Nat) (e : Nat), (∀ i, i < cs.length → psF F (e + 2 * i) = F.K.zero) → TF F e cs = F.K.zero
  | [], e, _ => T_nil F e
  | c :: cs, e, h => by
    have h0 : psF F e = F.K.zero := h 0 (Nat.zero_lt_succ _)
    rw [T_cons, h0, DetChain.mul_zero, F.K.zero_add]
    exact T_zero cs (e + 2) (fun i hi => by rw [idx2']; exact h (i + 1) (Nat.succ_lt_succ hi))

theorem T_skip (e c : Nat) (cs : List Nat) (h : psF F e = F.K.zero) : TF F e (c :: cs) = TF F (e + 2) cs := by
  rw [T_cons, h, DetChain.mul_zero, F.K.zero_add]

theorem skip_many (n : Nat) (m : Nat) : ∀ (i j e : Nat), (∀ i', i' < i → psF F (e + 2 * i') = F.K.zero) →
    TF F e (Frobenius.listC n j (i + m)) = TF F (e + 2 * i) (Frobenius.listC n (j + i) m)
  | 0, j, e, _ => by rw [Nat.zero_add]; rfl
  | i + 1, j, e, h => by
    rw [Nat.succ_add]
    show TF F e (Frobenius.C n j :: Frobenius.listC n (j + 1) (i + m)) = _
    rw [T_skip F e _ _ (h 0 (Nat.zero_lt_succ _) : psF F e = _),
      skip_many n m i (j + 1) (e + 2) (fun i' hi' => by rw [idx2']; exact h (i' + 1) (Nat.succ_lt_succ hi')),
      idx2', Nat.add_assoc j 1 i, Nat.add_comm 1 i]

theorem cub_factor (x : R) :
    CMInert.cub F.K x = F.K.mul x (F.K.add (F.K.mul x x) (F.K.neg F.K.one)) := by
  show F.K.add (F.K.mul (F.K.mul x x) x) (F.K.neg x) = _
  rw [F.K.distrib, mul_neg_r F.K, F.K.mul_comm x F.K.one, F.K.one_mul, F.K.mul_comm (F.K.mul x x) x]

theorem cub_factorF (x : R) :
    CMInert.cub F.K x = F.K.mul x (F.K.add (F.K.mul x x) (F.K.neg F.K.one)) := by
  show F.K.add (F.K.mul (F.K.mul x x) x) (F.K.neg x) = _
  lib_ring

theorem fin_hasse (k : Nat) (hk : F.h = 2 * k + 2) :
    sumK F.K (fun x => pw F.K (CMInert.cub F.K x) (2 * k + 2)) F.els
      = F.K.neg (nsm F.K (Frobenius.C (2 * k + 2) (k + 1)) (pw F.K (F.K.neg F.K.one) (k + 1))) := by
  have eA : sumK F.K (fun x => pw F.K (CMInert.cub F.K x) (2 * k + 2)) F.els
      = TF F (2 * k + 2) (Frobenius.row (2 * k + 2)) :=
    sumK_ext F.K _ _ (fun x => by
      rw [cub_factorF F x, pw_mul, ← ev_row]
      rfl) _
  rw [eA, Frobenius.row_eq, ar1 k,
    skip_many F (2 * k + 2) (k + 2) (k + 1) 0 (2 * k + 2) (fun i' hi' =>
      ps_low F k hk _ (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) (Nat.le_add_right _ _))
        (ar3 k i' (Nat.le_of_lt_succ hi'))),
    Nat.zero_add]
  show TF F (2 * k + 2 + 2 * (k + 1))
    (Frobenius.C (2 * k + 2) (k + 1) :: Frobenius.listC (2 * k + 2) (k + 1 + 1) (k + 1)) = _
  rw [T_cons, Frobenius.len_listC, ar2 k, ps_top F k hk,
    T_zero F _ _ (fun i hi => by
      rw [Frobenius.len_listC] at hi
      rw [Nat.add_assoc (2 * (2 * k + 1) + 1 + 1) 2 (2 * i)]
      exact ps_high F k hk _ (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le 1)) (Nat.le_add_right 2 _))
        (ar4 k i (Nat.le_of_lt_succ hi))),
    DetChain.add_zero', mul_neg_r F.K, F.K.mul_comm _ F.K.one, F.K.one_mul]

end FinHasse

#print axioms FinHasse.two_h
#print axioms FinHasse.ps_low
#print axioms FinHasse.ps_top
#print axioms FinHasse.ps_high
#print axioms FinHasse.sumK_zero'
#print axioms FinHasse.T_cons
#print axioms FinHasse.idx2'
#print axioms FinHasse.T_nil
#print axioms FinHasse.T_zero
#print axioms FinHasse.T_skip
#print axioms FinHasse.skip_many
#print axioms FinHasse.cub_factor
#print axioms FinHasse.cub_factorF
#print axioms FinHasse.fin_hasse
