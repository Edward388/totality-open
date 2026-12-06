/-
  lang/All11wE — T51 (11a weight-one factor, counting; port of lang/All27wE): **each α = a + bω with a + b = 6c + 1 and
  N α = n is hit by exactly one (j, k) in the box**: Σ_(j ∈ zl N) Σ_(k ∈ zl N) [k = c ∧ k − j = b] = 1 for N ≥ n
  (Bij11w.rep11 with j = c − b, k = c; Bij11wB.box_bound; HeckeMult.count_zl).
    nrm, R11, r11, R11_uniq, r11_delta, exp_jk, count11
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import W1.lang.Bij11w
import W1.lang.Bij11wB
import W1.lang.All27wE
import W1.lib.IntRing

namespace All11w

open DetChain YMChain FiniteRecChain HeckeMult

abbrev Z := LibInt.intR

/-- the norm from ℤ[(1 + √−11)/2]: N(a + bω) = a² + ab + 3b². -/
def nrm (a b : Int) : Int := a * a + a * b + 3 * (b * b)

/-- the relation between (j, k) and α = (6c + 1 − b) + bω. -/
def R11 (b c j k : Int) : Prop := k = c ∧ k - j = b

instance (b c j k : Int) : Decidable (R11 b c j k) := by unfold R11; exact inferInstance

def r11 (b c j k : Int) : Int := if R11 b c j k then Z.one else Z.zero

/-- two solutions of the relation coincide. -/
theorem R11_uniq (b c j k j0 k0 : Int) (h : R11 b c j k) (h0 : R11 b c j0 k0) : j = j0 ∧ k = k0 := by
  have hk : k = k0 := h.1.trans h0.1.symm
  refine ⟨?_, hk⟩
  calc j = k - (k - j) := by lib_int
    _ = k0 - b := by rw [h.2, hk]
    _ = k0 - (k0 - j0) := by rw [h0.2]
    _ = j0 := by lib_int

/-- the indicator is δ(j, j0)·δ(k, k0) once (j0, k0) is a solution. -/
theorem r11_delta (b c j0 k0 : Int) (h0 : R11 b c j0 k0) (j k : Int) : r11 b c j k = Z.mul (delta Z j j0) (delta Z k k0) := by
  unfold r11
  by_cases hj : j = j0
  · by_cases hk : k = k0
    · rw [ite_pos' _ _ (show R11 b c j k by rw [hj, hk]; exact h0)]
      unfold delta; rw [ite_pos' _ _ hj, ite_pos' _ _ hk]; rfl
    · rw [ite_neg' _ _ (fun hh => hk (R11_uniq b c j k j0 k0 hh h0).2)]
      unfold delta; rw [ite_neg' _ _ hk]; show (0 : Int) = _ * 0; lib_int
  · rw [ite_neg' _ _ (fun hh => hj (R11_uniq b c j k j0 k0 hh h0).1)]
    unfold delta; rw [ite_neg' _ _ hj]; show (0 : Int) = 0 * _; lib_int

/-- **the pentagonal exponent at j = c − b, k = c is N((6c + 1 − b) + bω).** -/
theorem exp_jk (b c : Int) :
    1 + (c - b) * (3 * (c - b) + 1) + 11 * (c * (3 * c + 1)) = nrm (6 * c + 1 - b) b := by
  unfold nrm
  calc 1 + (c - b) * (3 * (c - b) + 1) + 11 * (c * (3 * c + 1))
      = 1 + 3 * ((c - b) * (c - b)) + (c - b) + 33 * (c * c) + 11 * c := by lib_int
    _ = ((c - b) + 5 * c + 1) * ((c - b) + 5 * c + 1) + ((c - b) + 5 * c + 1) * (c - (c - b)) + 3 * ((c - (c - b)) * (c - (c - b))) :=
        Bij11w.rep11 (c - b) c
    _ = _ := by lib_int

/-- **exactly one (j, k) in the box for each α = (6c + 1 − b) + bω of norm n.** -/
theorem count11 (n N : Nat) (b c : Int) (h : nrm (6 * c + 1 - b) b = Int.ofNat n) (hN : n ≤ N) :
    sumK Z (fun j => sumK Z (fun k => r11 b c j k) (zl N)) (zl N) = Z.one := by
  have h0 : R11 b c (c - b) c := ⟨rfl, by lib_int⟩
  obtain ⟨bj, bk⟩ := Bij11wB.box_bound (c - b) c n ((exp_jk b c).trans h)
  rw [sumK_ext Z _ (fun j => Z.mul (delta Z j (c - b)) (sumK Z (fun k => delta Z k c) (zl N))) (fun j => by
    rw [mul_sumK]; exact sumK_ext Z _ _ (fun k => r11_delta _ _ _ _ h0 j k) _)]
  rw [sumK_ext Z _ (fun j => Z.mul (delta Z j (c - b)) Z.one) (fun j => by rw [count_zl Z c N (Nat.le_trans bk hN)]),
    ← sumK_mul, count_zl Z (c - b) N (Nat.le_trans bj hN)]
  rfl

end All11w

#print axioms All11w.nrm
#print axioms All11w.R11
#print axioms All11w.r11
#print axioms All11w.R11_uniq
#print axioms All11w.r11_delta
#print axioms All11w.exp_jk
#print axioms All11w.count11
