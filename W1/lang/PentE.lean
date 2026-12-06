/-
  lang/PentE — T47, cycle 568: exponent bookkeeping for the two-parameter finite triple product
  ∏_{k=1}^{N} (1 + x·a·Q^(k−1))(x + b·Q^(k−1)),  ab = Q,  coefficient of x^m = [2N; m]_Q · a^(Ta N m) · b^(Tb N m), with j = m − N:
    Ta = j(j+1)/2, Tb = j(j−1)/2 (as functions of j ∈ ℤ, in ℕ without division):
    tr2 k = k(k+1)/2,  Ta N m = tr2 (m − N) + tr2 (N − (m+1)),  Tb N m = tr2 (m − (N+1)) + tr2 (N − m).

    ta_up, ta_dn, tb_up, tb_dn (and the _eq forms), ta_shift, tb_shift
    ta_0, tb_0, ta_1, tb_1                      the boundary identities (m = 0, 1)
    ta_a, tb_a, ta_c, tb_c                      the identities behind the double Pascal step
  Lean 4 core only, proofs by hand (lib_nat), no axioms.
-/
import W1.lang.JacobiS

namespace QBinom

def tr2 : Nat → Nat
  | 0 => 0
  | k + 1 => tr2 k + (k + 1)

theorem tr2_succ (k : Nat) : tr2 (k + 1) = tr2 k + (k + 1) := rfl

def Ta (N m : Nat) : Nat := tr2 (m - N) + tr2 (N - (m + 1))
def Tb (N m : Nat) : Nat := tr2 (m - (N + 1)) + tr2 (N - m)

theorem ta_up (N t : Nat) : Ta N (N + t) = tr2 t := by
  show tr2 (N + t - N) + tr2 (N - (N + t + 1)) = _
  rw [sub_add_l, show N + t + 1 = N + (t + 1) by lib_nat, sub_add_r]; rfl

theorem ta_dn (m t : Nat) : Ta (m + 1 + t) m = tr2 t := by
  show tr2 (m - (m + 1 + t)) + tr2 (m + 1 + t - (m + 1)) = _
  rw [sub_add_l (m + 1) t, show m + 1 + t = m + (1 + t) by lib_nat, sub_add_r]; exact Nat.zero_add _

theorem tb_up (N t : Nat) : Tb N (N + 1 + t) = tr2 t := by
  show tr2 (N + 1 + t - (N + 1)) + tr2 (N - (N + 1 + t)) = _
  rw [sub_add_l (N + 1) t, show N + 1 + t = N + (1 + t) by lib_nat, sub_add_r]; rfl

theorem tb_dn (m t : Nat) : Tb (m + t) m = tr2 t := by
  show tr2 (m - (m + t + 1)) + tr2 (m + t - m) = _
  rw [sub_add_l m t, show m + t + 1 = m + (t + 1) by lib_nat, sub_add_r]; exact Nat.zero_add _

theorem ta_eq_up (N m t : Nat) (h : m = N + t) : Ta N m = tr2 t := by rw [h]; exact ta_up N t
theorem ta_eq_dn (N m t : Nat) (h : N = m + 1 + t) : Ta N m = tr2 t := by rw [h]; exact ta_dn m t
theorem tb_eq_up (N m t : Nat) (h : m = N + 1 + t) : Tb N m = tr2 t := by rw [h]; exact tb_up N t
theorem tb_eq_dn (N m t : Nat) (h : N = m + t) : Tb N m = tr2 t := by rw [h]; exact tb_dn m t

theorem ta_shift (N m : Nat) : Ta (N + 1) (m + 1) = Ta N m := by
  show tr2 (m + 1 - (N + 1)) + tr2 (N + 1 - (m + 1 + 1)) = tr2 (m - N) + tr2 (N - (m + 1))
  rw [LibInt.nsub_succ_succ, LibInt.nsub_succ_succ]

theorem tb_shift (N m : Nat) : Tb (N + 1) (m + 1) = Tb N m := by
  show tr2 (m + 1 - (N + 1 + 1)) + tr2 (N + 1 - (m + 1)) = tr2 (m - (N + 1)) + tr2 (N - m)
  rw [LibInt.nsub_succ_succ, LibInt.nsub_succ_succ]

theorem ta_0 (N : Nat) : Ta (N + 1) 0 = N + Ta N 0 := by
  rw [ta_eq_dn (N + 1) 0 N (by lib_nat)]
  cases N with
  | zero => rfl
  | succ u => rw [ta_eq_dn (u + 1) 0 u (by lib_nat), tr2_succ]; lib_nat

theorem tb_0 (N : Nat) : Tb (N + 1) 0 = N + 1 + Tb N 0 := by
  rw [tb_eq_dn (N + 1) 0 (N + 1) (by lib_nat), tb_eq_dn N 0 N (by lib_nat), tr2_succ]; lib_nat

theorem ta_1 (N : Nat) : 1 + Ta N 0 = N + Ta N 1 := by
  cases N with
  | zero => rfl
  | succ u =>
    cases u with
    | zero => rfl
    | succ v => rw [ta_eq_dn (v + 1 + 1) 0 (v + 1) (by lib_nat), ta_eq_dn (v + 1 + 1) 1 v (by lib_nat), tr2_succ]; lib_nat

theorem tb_1 (N : Nat) : Tb N 0 = N + Tb N 1 := by
  cases N with
  | zero => rfl
  | succ u => rw [tb_eq_dn (u + 1) 0 (u + 1) (by lib_nat), tb_eq_dn (u + 1) 1 u (by lib_nat), tr2_succ]; lib_nat

theorem ta_a (N m : Nat) : Ta N (m + 2) + N = (m + 2) + Ta (N + 1) (m + 2) := by
  cases Nat.lt_or_ge N (m + 2) with
  | inl h =>
    obtain ⟨t, ht⟩ := Cheb.le_dest2 (N + 1) (m + 2) h
    rw [ta_eq_up N (m + 2) (t + 1) (by rw [← ht]; lib_nat), ta_eq_up (N + 1) (m + 2) t (by rw [← ht]; lib_nat), tr2_succ, ← ht]; lib_nat
  | inr h =>
    obtain ⟨t, ht⟩ := Cheb.le_dest2 (m + 2) N h
    cases t with
    | zero =>
      rw [ta_eq_up N (m + 2) 0 (by rw [← ht]; lib_nat), ta_eq_dn (N + 1) (m + 2) 0 (by rw [← ht]; lib_nat), ← ht]; lib_nat
    | succ s =>
      rw [ta_eq_dn N (m + 2) s (by rw [← ht]; lib_nat), ta_eq_dn (N + 1) (m + 2) (s + 1) (by rw [← ht]; lib_nat), tr2_succ, ← ht]; lib_nat

theorem tb_a (N m : Nat) : 1 + Tb N (m + 2) + N = (m + 2) + Tb (N + 1) (m + 2) := by
  cases Nat.lt_or_ge N (m + 2) with
  | inl h =>
    obtain ⟨t, ht⟩ := Cheb.le_dest2 (N + 1) (m + 2) h
    cases t with
    | zero =>
      rw [tb_eq_up N (m + 2) 0 (by rw [← ht]; lib_nat), tb_eq_dn (N + 1) (m + 2) 0 (by rw [← ht]; lib_nat), ← ht]; lib_nat
    | succ s =>
      rw [tb_eq_up N (m + 2) (s + 1) (by rw [← ht]; lib_nat), tb_eq_up (N + 1) (m + 2) s (by rw [← ht]; lib_nat), tr2_succ, ← ht]; lib_nat
  | inr h =>
    obtain ⟨t, ht⟩ := Cheb.le_dest2 (m + 2) N h
    rw [tb_eq_dn N (m + 2) t (by rw [← ht]; lib_nat), tb_eq_dn (N + 1) (m + 2) (t + 1) (by rw [← ht]; lib_nat), tr2_succ, ← ht]; lib_nat

theorem ta_c (N m : Nat) (hm : m ≤ 2 * N) : 1 + N + Ta N m = (2 * N - m) + Ta (N + 1) (m + 2) := by
  obtain ⟨s, hs⟩ := Cheb.le_dest2 m (2 * N) hm
  have h2 : 2 * N - m = s := by rw [← hs]; exact ex_c.sub_add_l' s m
  rw [h2]
  cases Nat.lt_or_ge m N with
  | inl h =>
    obtain ⟨t, ht⟩ := Cheb.le_dest2 (m + 1) N h
    have hs' : s = m + 2 * t + 2 := by
      have := hs; rw [← ht] at this
      exact Cheb.add_rc m _ _ (this.trans (by lib_nat))
    rw [hs', ta_eq_dn N m t (by rw [← ht]; lib_nat)]
    cases t with
    | zero => rw [ta_eq_up (N + 1) (m + 2) 0 (by rw [← ht]; lib_nat), ← ht]; lib_nat
    | succ u => rw [ta_eq_dn (N + 1) (m + 2) u (by rw [← ht]; lib_nat), tr2_succ, ← ht]; lib_nat
  | inr h =>
    obtain ⟨t, ht⟩ := Cheb.le_dest2 N m h
    have hs' : s + t = N := Cheb.add_rc N _ _ ((show s + t + N = s + (t + N) by lib_nat).trans (by rw [ht]; exact hs.trans (by lib_nat)))
    rw [ta_eq_up N m t (by rw [← ht]; lib_nat), ta_eq_up (N + 1) (m + 2) (t + 1) (by rw [← ht]; lib_nat), tr2_succ, ← hs']; lib_nat

theorem tb_c (N m : Nat) (hm : m ≤ 2 * N) : N + Tb N m = (2 * N - m) + Tb (N + 1) (m + 2) := by
  obtain ⟨s, hs⟩ := Cheb.le_dest2 m (2 * N) hm
  have h2 : 2 * N - m = s := by rw [← hs]; exact ex_c.sub_add_l' s m
  rw [h2]
  cases Nat.lt_or_ge m N with
  | inl h =>
    obtain ⟨t, ht⟩ := Cheb.le_dest2 (m + 1) N h
    have hs' : s = m + 2 * t + 2 := by
      have := hs; rw [← ht] at this
      exact Cheb.add_rc m _ _ (this.trans (by lib_nat))
    rw [hs', tb_eq_dn N m (t + 1) (by rw [← ht]; lib_nat), tb_eq_dn (N + 1) (m + 2) t (by rw [← ht]; lib_nat), tr2_succ, ← ht]; lib_nat
  | inr h =>
    obtain ⟨t, ht⟩ := Cheb.le_dest2 N m h
    have hs' : s + t = N := Cheb.add_rc N _ _ ((show s + t + N = s + (t + N) by lib_nat).trans (by rw [ht]; exact hs.trans (by lib_nat)))
    rw [tb_eq_up (N + 1) (m + 2) t (by rw [← ht]; lib_nat)]
    cases t with
    | zero => rw [tb_eq_dn N m 0 (by rw [← ht]; lib_nat), ← hs']; lib_nat
    | succ u => rw [tb_eq_up N m u (by rw [← ht]; lib_nat), tr2_succ, ← hs']; lib_nat

end QBinom

#print axioms QBinom.ta_up
#print axioms QBinom.ta_dn
#print axioms QBinom.tb_up
#print axioms QBinom.tb_dn
#print axioms QBinom.ta_eq_up
#print axioms QBinom.ta_eq_dn
#print axioms QBinom.tb_eq_up
#print axioms QBinom.tb_eq_dn
#print axioms QBinom.ta_shift
#print axioms QBinom.tb_shift
#print axioms QBinom.ta_0
#print axioms QBinom.tb_0
#print axioms QBinom.ta_1
#print axioms QBinom.tb_1
#print axioms QBinom.ta_a
#print axioms QBinom.tb_a
#print axioms QBinom.ta_c
#print axioms QBinom.tb_c
