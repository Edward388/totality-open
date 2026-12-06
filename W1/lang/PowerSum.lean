/-
  lang/PowerSum — T43, cycle 27: power sums over 𝔽_p.

  p = J + 2 prime, ℤ/p = ring (J + 1), the residues listed once each by CMInert.allZ.
    nz, mem_nz, dist_nz, len_nz    the nonzero residues 1, …, p − 1
    exists_nonroot                 1 ≤ k ≤ p − 2 ⇒ some g ≠ 0 has g^k ≠ 1    (RootBound: x^k − 1 has ≤ k roots)
    power_sum_zero                 Σ_x x^k = 0 for 1 ≤ k ≤ p − 2             (reindex x ↦ g x)
    power_sum_top                  Σ_x x^(p−1) = −1                           (Fermat on p − 1 units)
  These give the point count of a curve mod p from one coefficient: for f of degree < 2(p − 1),
  Σ_x f(x)^((p−1)/2) ≡ −(coefficient of x^(p−1)) — the Hasse invariant, which determines a_p mod p
  (next: a_p(y² = x³ − x) ≡ ±2u mod p at split p = u² + v², with lang/TwoSquares).

  Lean 4 core only, proofs by hand, no axioms.
-/
import W1.lang.EulerHard
import W1.lang.CMInert

namespace PowerSum

open FTAChain ZMod YMChain FiniteRecChain RootBound

variable (J : Nat)

def nz : Nat → List (Zp (J + 1))
  | 0 => []
  | n + 1 => mk (J + 1) (n + 1) :: nz n

theorem len_nz : ∀ n, (nz J n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (len_nz n)

theorem mem_nz (s : Zp (J + 1)) : ∀ n, memL s (nz J n) → ∃ i, 1 ≤ i ∧ i ≤ n ∧ s = mk (J + 1) i
  | 0, h => False.elim h
  | n + 1, h => by
    cases h with
    | inl e => exact ⟨n + 1, Nat.succ_le_succ (Nat.zero_le n), Nat.le_refl _, e⟩
    | inr e =>
      match mem_nz s n e with
      | ⟨i, h1, h2, hi⟩ => exact ⟨i, h1, Nat.le_succ_of_le h2, hi⟩

theorem dist_nz : ∀ n, n ≤ J + 1 → Dist (nz J n)
  | 0, _ => trivial
  | n + 1, hn => ⟨fun s hs e => by
      match mem_nz J s n hs with
      | ⟨i, _, h2, hi⟩ =>
        have hv := congrArg Subtype.val (hi.symm.trans e)
        have a : md (J + 1) i = i := md_small _ i (Nat.lt_of_le_of_lt h2 (Nat.lt_of_succ_le (Nat.le_succ_of_le hn)))
        have b : md (J + 1) (n + 1) = n + 1 := md_small _ (n + 1) (Nat.lt_succ_of_le hn)
        have c : i = n + 1 := a.symm.trans (hv.trans b)
        rw [c] at h2
        exact Nat.not_succ_le_self n h2,
    dist_nz n (Nat.le_of_succ_le hn)⟩

theorem mk_ne_zero (i : Nat) (h1 : 1 ≤ i) (h2 : i ≤ J + 1) : mk (J + 1) i ≠ (ring (J + 1)).zero := fun e => by
  have hv := congrArg Subtype.val e
  have a : md (J + 1) i = i := md_small _ i (Nat.lt_succ_of_le h2)
  have : i = 0 := a.symm.trans hv
  rw [this] at h1
  exact Nat.not_succ_le_zero 0 h1

theorem one_ne_zero' : (ring (J + 1)).one ≠ (ring (J + 1)).zero := fun e => by
  have := congrArg Subtype.val e
  rw [TwoPower.one_val] at this
  exact Nat.noConfusion this

theorem find_nonroot (k : Nat) : ∀ l : List (Zp (J + 1)),
    (∃ g, memL g l ∧ Frobenius.pw (ring (J + 1)) g (k + 1) ≠ (ring (J + 1)).one) ∨
    (∀ g, memL g l → Frobenius.pw (ring (J + 1)) g (k + 1) = (ring (J + 1)).one)
  | [] => Or.inr (fun _ h => False.elim h)
  | a :: l => by
    by_cases ha : Frobenius.pw (ring (J + 1)) a (k + 1) = (ring (J + 1)).one
    · cases find_nonroot k l with
      | inl h =>
        match h with
        | ⟨g, hg, e⟩ => exact Or.inl ⟨g, Or.inr hg, e⟩
      | inr h =>
        exact Or.inr (fun g hg => by
          cases hg with
          | inl e => rw [e]; exact ha
          | inr e => exact h g e)
    · exact Or.inl ⟨a, Or.inl rfl, ha⟩

/-- **A non-root of x^k − 1** for 1 ≤ k ≤ p − 2. -/
theorem exists_nonroot (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (k : Nat) (hk : k + 1 ≤ J) :
    ∃ g : Zp (J + 1), g ≠ (ring (J + 1)).zero ∧ Frobenius.pw (ring (J + 1)) g (k + 1) ≠ (ring (J + 1)).one := by
  cases find_nonroot J k (nz J (J + 1)) with
  | inl h =>
    match h with
    | ⟨g, hg, e⟩ =>
      match mem_nz J g (J + 1) hg with
      | ⟨i, h1, h2, hi⟩ => exact ⟨g, by rw [hi]; exact mk_ne_zero J i h1 h2, e⟩
  | inr h =>
    exfalso
    have := root_bound (ring (J + 1)) (nozd J hpr) (k + 1) (ring (J + 1)).one
      (EulerHard.binomL.zerosThen (ring (J + 1)) k) (one_ne_zero' J) (EulerHard.len_zerosThen _ k)
      (nz J (J + 1)) (dist_nz J (J + 1) (Nat.le_refl _))
      (fun r hr => by
        show evH (ring (J + 1)) r (EulerHard.binomL (ring (J + 1)) k) = _
        rw [EulerHard.ev_binom, h r hr, (ring (J + 1)).add_neg])
    rw [len_nz] at this
    exact Nat.not_succ_le_self J (Nat.le_trans this hk)

/-- **Power sums vanish**: `Σ_x x^k = 0` for `1 ≤ k ≤ p − 2`. -/
theorem power_sum_zero (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (k : Nat) (hk : k + 1 ≤ J) :
    sumK (ring (J + 1)) (fun x => Frobenius.pw (ring (J + 1)) x (k + 1)) (CMInert.allZ (J + 1) (J + 1 + 1))
      = (ring (J + 1)).zero := by
  match exists_nonroot J hpr k hk with
  | ⟨g, hg0, hg⟩ =>
    have hre := reindex (ring (J + 1)) (CMInert.allZ (J + 1) (J + 1 + 1)) (CMInert.complete_allZ (J + 1) (ring (J + 1)))
      ((ring (J + 1)).mul g) ((ring (J + 1)).mul (Frobenius.pw (ring (J + 1)) g J))
      (fun x => by rw [← (ring (J + 1)).mul_assoc, inv_exists J hpr g hg0, (ring (J + 1)).one_mul])
      (fun y => by rw [← (ring (J + 1)).mul_assoc, (ring (J + 1)).mul_comm g, inv_exists J hpr g hg0, (ring (J + 1)).one_mul])
      (fun x => Frobenius.pw (ring (J + 1)) x (k + 1))
    have e : sumK (ring (J + 1)) (fun x => Frobenius.pw (ring (J + 1)) ((ring (J + 1)).mul g x) (k + 1))
        (CMInert.allZ (J + 1) (J + 1 + 1))
        = (ring (J + 1)).mul (Frobenius.pw (ring (J + 1)) g (k + 1))
          (sumK (ring (J + 1)) (fun x => Frobenius.pw (ring (J + 1)) x (k + 1)) (CMInert.allZ (J + 1) (J + 1 + 1))) := by
      rw [mul_sumK]
      exact sumK_ext _ _ _ (fun x => Frobenius.pw_mul _ g x (k + 1)) _
    rw [e] at hre
    have e2 : (ring (J + 1)).mul ((ring (J + 1)).add (Frobenius.pw (ring (J + 1)) g (k + 1)) ((ring (J + 1)).neg (ring (J + 1)).one))
        (sumK (ring (J + 1)) (fun x => Frobenius.pw (ring (J + 1)) x (k + 1)) (CMInert.allZ (J + 1) (J + 1 + 1)))
        = (ring (J + 1)).zero := by
      rw [DetChain.right_distrib, hre, DetChain.neg_mul_left, (ring (J + 1)).one_mul, (ring (J + 1)).add_neg]
    cases nozd J hpr _ _ e2 with
    | inl h =>
      exfalso
      apply hg
      have h' := congrArg (fun z => (ring (J + 1)).add z (ring (J + 1)).one) h
      show Frobenius.pw (ring (J + 1)) g (k + 1) = (ring (J + 1)).one
      have := h'.trans ((ring (J + 1)).zero_add _)
      rw [(ring (J + 1)).add_assoc, DetChain.add_neg', DetChain.add_zero'] at this
      exact this
    | inr h => exact h

theorem sum_top_partial (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) : ∀ n, n ≤ J + 1 →
    sumK (ring (J + 1)) (fun x => Frobenius.pw (ring (J + 1)) x (J + 1)) (CMInert.allZ (J + 1) (n + 1)) = mk (J + 1) n
  | 0, _ => by
    show (ring (J + 1)).add ((ring (J + 1)).mul (Frobenius.pw (ring (J + 1)) (mk (J + 1) 0) J) (mk (J + 1) 0))
      (ring (J + 1)).zero = mk (J + 1) 0
    rw [DetChain.add_zero']
    exact DetChain.mul_zero (ring (J + 1)) _
  | n + 1, hn => by
    show sumK (ring (J + 1)) _ (CMInert.allZ (J + 1) (n + 1) ++ [mk (J + 1) (n + 1)]) = _
    rw [CMInert.sumK_app', sum_top_partial hpr n (Nat.le_of_succ_le hn)]
    show (ring (J + 1)).add (mk (J + 1) n) ((ring (J + 1)).add (Frobenius.pw (ring (J + 1)) (mk (J + 1) (n + 1)) (J + 1))
      (ring (J + 1)).zero) = _
    rw [DetChain.add_zero', unit_pow J hpr _ (mk_ne_zero J (n + 1) (Nat.succ_le_succ (Nat.zero_le n)) hn),
      TwoPower.mk_add_one]

/-- **The top power sum**: `Σ_x x^(p−1) = −1`. -/
theorem power_sum_top (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) :
    sumK (ring (J + 1)) (fun x => Frobenius.pw (ring (J + 1)) x (J + 1)) (CMInert.allZ (J + 1) (J + 1 + 1))
      = (ring (J + 1)).neg (ring (J + 1)).one := by
  rw [sum_top_partial J hpr (J + 1) (Nat.le_refl _)]
  apply Subtype.ext
  rw [TwoPower.negone_val]
  exact md_small _ (J + 1) (Nat.lt_succ_self _)

end PowerSum

#print axioms PowerSum.len_nz
#print axioms PowerSum.mem_nz
#print axioms PowerSum.dist_nz
#print axioms PowerSum.mk_ne_zero
#print axioms PowerSum.one_ne_zero'
#print axioms PowerSum.find_nonroot
#print axioms PowerSum.exists_nonroot
#print axioms PowerSum.power_sum_zero
#print axioms PowerSum.sum_top_partial
#print axioms PowerSum.power_sum_top
