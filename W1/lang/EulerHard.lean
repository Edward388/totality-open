/-
  lang/EulerHard — T43, cycle 19: Euler's criterion, the hard half.  p = 2m + 3 prime, ℤ/p.

    ev_binom        the coefficient list [1, 0, …, 0, −1] (length m + 2) evaluates to x^(m+1) − 1
    mk_cancel       mk a + mk d = mk a ⇒ p | d
    squares_dist    the residues of 1², 2², …, (m+1)² are pairwise distinct
    euler_hard      x^(m+1) = 1 ⇒ x is a square
  Proof: the m + 1 distinct squares are roots of X^(m+1) − 1 (Euler.euler_square); a non-square root would give
  m + 2 distinct roots of a polynomial of degree m + 1 (RootBound.root_bound).

  Lean 4 core only, proofs by hand, no axioms.
-/
import W1.lang.Euler
import W1.lang.RootBound
import W1.lang.PrimeOneModQ

namespace EulerHard

open FTAChain ZMod TwoPower RootBound

/-- `[1, 0, …, 0, −1]` with `k` zeros. -/
def binomL {R : Type} (K : DetChain.CRing R) (k : Nat) : List R := K.one :: zerosThen K k

where
  zerosThen {R : Type} (K : DetChain.CRing R) : Nat → List R
    | 0 => [K.neg K.one]
    | k + 1 => K.zero :: zerosThen K k

theorem len_zerosThen {R : Type} (K : DetChain.CRing R) : ∀ k, (binomL.zerosThen K k).length = k + 1
  | 0 => rfl
  | k + 1 => congrArg Nat.succ (len_zerosThen K k)

theorem ev_zerosThen {R : Type} (K : DetChain.CRing R) (x : R) : ∀ k, evH K x (binomL.zerosThen K k) = K.neg K.one
  | 0 => by
    show K.add (K.mul (K.neg K.one) K.one) K.zero = K.neg K.one
    rw [DetChain.add_zero', K.mul_comm, K.one_mul]
  | k + 1 => by
    show K.add (K.mul K.zero _) (evH K x (binomL.zerosThen K k)) = K.neg K.one
    rw [DetChain.zero_mul', K.zero_add, ev_zerosThen K x k]

/-- `evH [1, 0, …, 0, −1] x = x^(k+1) − 1`. -/
theorem ev_binom {R : Type} (K : DetChain.CRing R) (x : R) (k : Nat) :
    evH K x (binomL K k) = K.add (Frobenius.pw K x (k + 1)) (K.neg K.one) := by
  show K.add (K.mul K.one (Frobenius.pw K x (binomL.zerosThen K k).length)) (evH K x (binomL.zerosThen K k)) = _
  rw [len_zerosThen, K.one_mul, ev_zerosThen]

theorem mk_cancel (m a d : Nat) (h : (ZMod.ring m).add (mk m a) (mk m d) = mk m a) : Dv (m + 1) d := by
  have e : (ZMod.ring m).add (mk m a) (mk m d) = (ZMod.ring m).add (mk m a) (ZMod.ring m).zero := by
    rw [h, DetChain.add_zero']
  have := DetChain.add_cancel_left (ZMod.ring m) _ _ _ e
  exact md_zero_dv m d (congrArg Subtype.val this)

theorem sq_expand (y e : Nat) : (y + e) * (y + e) = y * y + e * (y + (y + e)) := by
  rw [nleft_distrib, nright_distrib, nright_distrib, nleft_distrib e y (y + e), nleft_distrib e y e,
    nmul_comm y e, nadd_assoc]

variable (m : Nat)

theorem no_dvd (P n : Nat) (h0 : 0 < n) (hlt : n < P) : ¬ Dv P n := by
  intro hd
  cases n with
  | zero => exact Nat.lt_irrefl 0 h0
  | succ j =>
    obtain ⟨k, hk⟩ := dv_le P j hd
    exact Nat.not_le_of_lt hlt (Nat.le.intro hk)

theorem two_m (m : Nat) : 2 * m = m + m := by
  rw [nmul_comm 2 m]; show m * 1 + m = m + m; rw [nmul_one]

/-- **Distinct half-squares.** `1 ≤ y`, `1 ≤ e`, `y + e ≤ m + 1` ⇒ `y² ≢ (y+e)² (mod 2m + 3)`. -/
theorem sq_ne (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1)
    (y e : Nat) (hy : 1 ≤ y) (he : 1 ≤ e) (hz : y + e ≤ m + 1) :
    mk (2 * m + 1 + 1) (y * y) ≠ mk (2 * m + 1 + 1) ((y + e) * (y + e)) := by
  intro h
  rw [sq_expand, ← PrimeOneModQ.mk_add] at h
  have hd := mk_cancel (2 * m + 1 + 1) (y * y) (e * (y + (y + e))) h.symm
  have hP : 2 * m + 1 + 1 + 1 = m + (m + 1) + 1 + 1 := by rw [two_m]; rfl
  -- e ≤ m
  have hem : e < 2 * m + 1 + 1 + 1 := by
    have h1 : e + 1 ≤ m + 1 := Nat.le_trans (by rw [Nat.add_comm e 1]; exact Nat.add_le_add_right hy e) hz
    rw [hP]
    exact Nat.lt_of_le_of_lt (Nat.le_of_succ_le_succ h1)
      (Nat.lt_succ_of_le (Nat.le_succ_of_le (Nat.le_add_right m (m + 1))))
  -- y + (y + e) ≤ m + (m + 1)
  have hyz : y + (y + e) < 2 * m + 1 + 1 + 1 := by
    have h2 : y + 1 ≤ m + 1 := Nat.le_trans (Nat.add_le_add_left he y) hz
    have h3 : y + (y + e) ≤ m + (m + 1) := Nat.add_le_add (Nat.le_of_succ_le_succ h2) hz
    rw [hP]
    exact Nat.lt_succ_of_le (Nat.le_succ_of_le h3)
  obtain ⟨e', he'⟩ := Nat.le.dest he
  have he2 : e = e' + 1 := by rw [← he', Nat.add_comm]
  rw [he2] at hd
  cases euclid_core (2 * m + 1) e' (y + (y + (e' + 1))) hpr hd with
  | inl h1 => exact no_dvd _ (e' + 1) (Nat.zero_lt_succ e') (he2 ▸ hem) h1
  | inr h2 =>
    exact no_dvd _ (y + (y + (e' + 1))) (Nat.lt_of_lt_of_le (Nat.zero_lt_succ e')
      (Nat.le_trans (Nat.le_add_left (e' + 1) y) (Nat.le_add_left (y + (e' + 1)) y)))
      (he2 ▸ hyz) h2

/-- The residues of `1², …, k²`. -/
def sqs : Nat → List (Zp (2 * m + 1 + 1))
  | 0 => []
  | k + 1 => mk (2 * m + 1 + 1) ((k + 1) * (k + 1)) :: sqs k

theorem len_sqs : ∀ k, (sqs m k).length = k
  | 0 => rfl
  | k + 1 => congrArg Nat.succ (len_sqs k)

theorem mem_sqs : ∀ k s, YMChain.memL s (sqs m k) → ∃ y, 1 ≤ y ∧ y ≤ k ∧ s = mk (2 * m + 1 + 1) (y * y)
  | 0, _, h => absurd h (fun z => z)
  | k + 1, s, h => by
    cases h with
    | inl e => exact ⟨k + 1, Nat.succ_le_succ (Nat.zero_le k), Nat.le_refl _, e⟩
    | inr h' =>
      obtain ⟨y, h1, h2, h3⟩ := mem_sqs k s h'
      exact ⟨y, h1, Nat.le_succ_of_le h2, h3⟩

theorem dist_sqs (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) :
    ∀ k, k ≤ m + 1 → Dist (sqs m k)
  | 0, _ => trivial
  | k + 1, hk => by
    refine ⟨fun s hs => ?_, dist_sqs hpr k (Nat.le_of_succ_le hk)⟩
    obtain ⟨y, hy1, hyk, hs'⟩ := mem_sqs m k s hs
    rw [hs']
    obtain ⟨e, he⟩ := Nat.le.dest (Nat.succ_le_succ hyk)
    -- y + 1 + e = k + 1, so (k+1) = y + (e + 1)
    have hz : y + (e + 1) = k + 1 := by
      have he' : y + 1 + e = k + 1 := he
      rw [← he', Nat.add_right_comm, Nat.add_assoc]
    have hne := sq_ne m hpr y (e + 1) hy1 (Nat.succ_le_succ (Nat.zero_le e)) (by rw [hz]; exact hk)
    rw [hz] at hne
    exact hne

/-- `mk y ≠ 0` for `1 ≤ y ≤ m + 1`. -/
theorem mk_ne_zero (y : Nat) (h1 : 1 ≤ y) (h2 : y ≤ m + 1) : mk (2 * m + 1 + 1) y ≠ (ZMod.ring (2 * m + 1 + 1)).zero := by
  intro e
  have := congrArg Subtype.val e
  have hlt : y < 2 * m + 1 + 1 + 1 := by
    rw [two_m]
    exact Nat.lt_of_le_of_lt h2 (Nat.succ_lt_succ (Nat.lt_succ_of_le (Nat.le_succ_of_le (Nat.le_add_left m m))))
  rw [show (mk (2 * m + 1 + 1) y).val = y from md_small (2 * m + 1 + 1) y hlt] at this
  rw [this] at h1
  exact Nat.not_succ_le_zero 0 h1

/-- **Euler's criterion, hard half**: `x^((p−1)/2) = 1 ⇒ x` is a square (p = 2m + 3). -/
theorem euler_hard (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1)
    (x : Zp (2 * m + 1 + 1)) (hx : Frobenius.pw (ZMod.ring (2 * m + 1 + 1)) x (m + 1) = (ZMod.ring (2 * m + 1 + 1)).one) :
    ∃ y : Zp (2 * m + 1 + 1), (ZMod.ring (2 * m + 1 + 1)).mul y y = x := by
  -- is x among the half-squares?
  have decide_mem : ∀ l : List (Zp (2 * m + 1 + 1)), (∃ s, YMChain.memL s l ∧ s = x) ∨ (∀ s, YMChain.memL s l → s ≠ x) := by
    intro l
    induction l with
    | nil => exact Or.inr (fun s h => absurd h (fun z => z))
    | cons a l ih =>
      by_cases ha : a = x
      · exact Or.inl ⟨a, Or.inl rfl, ha⟩
      · cases ih with
        | inl h => obtain ⟨s, hs, e⟩ := h; exact Or.inl ⟨s, Or.inr hs, e⟩
        | inr h => exact Or.inr (fun s hs => by cases hs with
            | inl e => rw [e]; exact ha
            | inr h' => exact h s h')
  have root : ∀ s : Zp (2 * m + 1 + 1), Frobenius.pw (ZMod.ring (2 * m + 1 + 1)) s (m + 1) = (ZMod.ring (2 * m + 1 + 1)).one →
      evH (ZMod.ring (2 * m + 1 + 1)) s (binomL (ZMod.ring (2 * m + 1 + 1)) m) = (ZMod.ring (2 * m + 1 + 1)).zero := fun s hs => by
    rw [ev_binom, hs, (ZMod.ring (2 * m + 1 + 1)).add_neg]
  cases decide_mem (sqs m (m + 1)) with
  | inl h =>
    obtain ⟨s, hs, e⟩ := h
    obtain ⟨y, _, _, hy⟩ := mem_sqs m (m + 1) s hs
    exact ⟨mk (2 * m + 1 + 1) y, by rw [TwoPower.mk_mul, ← hy, e]⟩
  | inr h =>
    exfalso
    have hd : Dist (x :: sqs m (m + 1)) :=
      ⟨fun s hs => h s hs, dist_sqs m hpr (m + 1) (Nat.le_refl _)⟩
    have hroots : ∀ r, YMChain.memL r (x :: sqs m (m + 1)) →
        evH (ZMod.ring (2 * m + 1 + 1)) r (binomL (ZMod.ring (2 * m + 1 + 1)) m) = (ZMod.ring (2 * m + 1 + 1)).zero := by
      intro r hr
      cases hr with
      | inl e => rw [e]; exact root x hx
      | inr hr' =>
        obtain ⟨y, h1, h2, hy⟩ := mem_sqs m (m + 1) r hr'
        rw [hy, ← TwoPower.mk_mul]
        exact root _ (Euler.euler_square m hpr (mk (2 * m + 1 + 1) y) (mk_ne_zero m y h1 h2))
    have hone : (ZMod.ring (2 * m + 1 + 1)).one ≠ (ZMod.ring (2 * m + 1 + 1)).zero := fun e => by
      have := congrArg Subtype.val e
      rw [TwoPower.one_val] at this
      exact Nat.noConfusion this
    have := root_bound (ZMod.ring (2 * m + 1 + 1)) (nozd (2 * m + 1) hpr) (m + 1) (ZMod.ring (2 * m + 1 + 1)).one
      (binomL.zerosThen (ZMod.ring (2 * m + 1 + 1)) m) hone (len_zerosThen _ m) (x :: sqs m (m + 1)) hd hroots
    rw [show (x :: sqs m (m + 1)).length = m + 1 + 1 from congrArg Nat.succ (len_sqs m (m + 1))] at this
    exact Nat.not_succ_le_self (m + 1) this

end EulerHard

#print axioms EulerHard.len_zerosThen
#print axioms EulerHard.ev_zerosThen
#print axioms EulerHard.ev_binom
#print axioms EulerHard.mk_cancel
#print axioms EulerHard.sq_expand
#print axioms EulerHard.no_dvd
#print axioms EulerHard.two_m
#print axioms EulerHard.sq_ne
#print axioms EulerHard.len_sqs
#print axioms EulerHard.mem_sqs
#print axioms EulerHard.dist_sqs
#print axioms EulerHard.mk_ne_zero
#print axioms EulerHard.euler_hard
