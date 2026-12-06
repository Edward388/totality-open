/-
  lang/CMInert — T43, cycle 22 (GL2 over ℚ, CM form of y² = x³ − x): a_p = 0 at every inert prime p ≡ 3 (mod 4).

  p = 4k + 3, ℤ/p (lang/ZMod), χ(z) = z^((p−1)/2) = z^(2k+1).
    allZ, complete_allZ   the residues 0, …, p−1 listed once each (FiniteRecChain.Complete)
    sum_neg_fun, cub_neg  Σ(−F) = −ΣF; (−x)³ − (−x) = −(x³ − x)
    char_sum_cm           Σ_x χ(x³ − x) = 0
  Since #E(F_p) = p + 1 + Σ_x χ(x³ − x), this is a_p = 0 for every p ≡ 3 (mod 4) — the inert primes of ℚ(i), where the
  Galois side (Dihedral.ind_inert: the trace of Ind ψ vanishes off the index-2 subgroup) also gives 0.
  Checked earlier (cycle 5): a_p = 0 for all p ≡ 3 (mod 4) below 400.

  Lean 4 core only, proofs by hand, no axioms.
-/
import W1.lang.ZMod
import W1.lang.TwoPower
import W1.FiniteRecChain

namespace CMInert

open FTAChain ZMod YMChain FiniteRecChain

variable (m : Nat)

def allZ : Nat → List (Zp m)
  | 0 => []
  | k + 1 => allZ k ++ [mk m k]

theorem sumK_app' {R : Type} (Rg : DetChain.CRing R) {A : Type} (f : A → R) :
    ∀ l l' : List A, sumK Rg f (l ++ l') = Rg.add (sumK Rg f l) (sumK Rg f l')
  | [], l' => (Rg.zero_add _).symm
  | a :: l, l' => by
    show Rg.add (f a) (sumK Rg f (l ++ l')) = Rg.add (Rg.add (f a) (sumK Rg f l)) (sumK Rg f l')
    rw [sumK_app' Rg f l l', Rg.add_assoc]

/-- Each residue `z` occurs among `mk 0, …, mk (k−1)` exactly once if `z.val < k`, else not at all. -/
theorem count_allZ {R : Type} (Rg : DetChain.CRing R) (z : Zp m) : ∀ k, k ≤ m + 1 →
    sumK Rg (fun y => delta Rg y z) (allZ m k) = (if z.val < k then Rg.one else Rg.zero)
  | 0, _ => by
    show Rg.zero = (if z.val < 0 then Rg.one else Rg.zero)
    rw [ite_neg' _ _ (Nat.not_lt_zero _)]
  | k + 1, hk => by
    show sumK Rg (fun y => delta Rg y z) (allZ m k ++ [mk m k]) = _
    rw [sumK_app', count_allZ Rg z k (Nat.le_of_succ_le hk)]
    show Rg.add (if z.val < k then Rg.one else Rg.zero) (Rg.add (delta Rg (mk m k) z) Rg.zero) = _
    rw [DetChain.add_zero']
    have hmk : (mk m k).val = k := md_small m k (Nat.lt_of_succ_le hk)
    by_cases hz : z.val < k
    · have hne : ¬ mk m k = z := fun e => by rw [← e, hmk] at hz; exact Nat.lt_irrefl k hz
      rw [ite_pos' _ _ hz, ite_pos' _ _ (Nat.lt_succ_of_lt hz)]
      show Rg.add Rg.one (if mk m k = z then Rg.one else Rg.zero) = Rg.one
      rw [ite_neg' _ _ hne, DetChain.add_zero']
    · rw [ite_neg' _ _ hz]
      by_cases hzk : z.val = k
      · have he : mk m k = z := Subtype.ext (hmk.trans hzk.symm)
        rw [ite_pos' _ _ (by rw [hzk]; exact Nat.lt_succ_self k)]
        show Rg.add Rg.zero (if mk m k = z then Rg.one else Rg.zero) = Rg.one
        rw [ite_pos' _ _ he, Rg.zero_add]
      · have hne : ¬ mk m k = z := fun e => hzk (by rw [← e]; exact hmk)
        have hnl : ¬ z.val < k + 1 := fun h => by
          cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with
          | inl h' => exact hz h'
          | inr h' => exact hzk h'
        rw [ite_neg' _ _ hnl]
        show Rg.add Rg.zero (if mk m k = z then Rg.one else Rg.zero) = Rg.zero
        rw [ite_neg' _ _ hne, Rg.zero_add]

theorem complete_allZ {R : Type} (Rg : DetChain.CRing R) : Complete Rg (allZ m (m + 1)) := fun z => by
  rw [count_allZ m Rg z (m + 1) (Nat.le_refl _), ite_pos' _ _ z.property]

theorem sum_neg_fun {R : Type} (Rg : DetChain.CRing R) {A : Type} (f : A → R) :
    ∀ l : List A, sumK Rg (fun x => Rg.neg (f x)) l = Rg.neg (sumK Rg f l)
  | [] => (DetChain.neg_unique Rg _ _ (Rg.zero_add Rg.zero))
  | a :: l => by
    show Rg.add (Rg.neg (f a)) (sumK Rg (fun x => Rg.neg (f x)) l) = Rg.neg (Rg.add (f a) (sumK Rg f l))
    rw [sum_neg_fun Rg f l]
    apply DetChain.neg_unique
    rw [DetChain.add_mid4, DetChain.add_neg', DetChain.add_neg', Rg.zero_add]

/-- `x³ − x`. -/
def cub {R : Type} (Rg : DetChain.CRing R) (x : R) : R := Rg.add (Rg.mul (Rg.mul x x) x) (Rg.neg x)

theorem cub_neg {R : Type} (Rg : DetChain.CRing R) (x : R) : cub Rg (Rg.neg x) = Rg.neg (cub Rg x) := by
  show Rg.add (Rg.mul (Rg.mul (Rg.neg x) (Rg.neg x)) (Rg.neg x)) (Rg.neg (Rg.neg x)) = Rg.neg (Rg.add (Rg.mul (Rg.mul x x) x) (Rg.neg x))
  have nn : Rg.mul (Rg.neg x) (Rg.neg x) = Rg.mul x x := by
    rw [DetChain.neg_mul_left, Rg.mul_comm x (Rg.neg x), DetChain.neg_mul_left, DetChain.neg_neg']
  rw [nn, Rg.mul_comm (Rg.mul x x) (Rg.neg x), DetChain.neg_mul_left, Rg.mul_comm x (Rg.mul x x)]
  apply DetChain.neg_unique
  rw [DetChain.add_mid4, DetChain.add_neg', DetChain.neg_neg', Rg.add_neg, Rg.zero_add]

/-- **The CM character sum vanishes at inert primes** (p = 4k + 3, written 2m + 3 with m = 2k). -/
theorem char_sum_cm (k : Nat) (hpr : ∀ d, Dv d (2 * (2 * k) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (2 * k) + 1 + 1 + 1) :
    sumK (ZMod.ring (2 * (2 * k) + 1 + 1))
      (fun x => Frobenius.pw (ZMod.ring (2 * (2 * k) + 1 + 1)) (cub (ZMod.ring (2 * (2 * k) + 1 + 1)) x) (2 * k + 1))
      (allZ (2 * (2 * k) + 1 + 1) (2 * (2 * k) + 1 + 1 + 1)) = (ZMod.ring (2 * (2 * k) + 1 + 1)).zero := by
  let K := ZMod.ring (2 * (2 * k) + 1 + 1)
  let F := fun x => Frobenius.pw K (cub K x) (2 * k + 1)
  have hc := complete_allZ (2 * (2 * k) + 1 + 1) K
  -- Σ F(−x) = Σ F(x)
  have hre := reindex K (allZ _ _) hc K.neg K.neg (fun x => DetChain.neg_neg' K x) (fun x => DetChain.neg_neg' K x) F
  -- F(−x) = −F(x)
  have hodd : ∀ x, F (K.neg x) = K.neg (F x) := fun x => by
    show Frobenius.pw K (cub K (K.neg x)) (2 * k + 1) = K.neg (Frobenius.pw K (cub K x) (2 * k + 1))
    rw [cub_neg]
    have e : K.neg (cub K x) = K.mul (K.neg K.one) (cub K x) := by rw [DetChain.neg_mul_left, K.one_mul]
    rw [e, Frobenius.pw_mul, TwoPower.negone_odd' (2 * (2 * k) + 1) k, DetChain.neg_mul_left, K.one_mul]
  rw [sumK_ext K _ _ hodd, sum_neg_fun] at hre
  -- S = −S ⇒ (1 + 1) S = 0
  have e2 : K.mul (K.add K.one K.one) (sumK K F (allZ (2 * (2 * k) + 1 + 1) (2 * (2 * k) + 1 + 1 + 1))) = K.zero := by
    rw [DetChain.right_distrib, K.one_mul]
    have hs : K.add (sumK K F (allZ (2 * (2 * k) + 1 + 1) (2 * (2 * k) + 1 + 1 + 1))) (sumK K F (allZ (2 * (2 * k) + 1 + 1) (2 * (2 * k) + 1 + 1 + 1)))
        = K.add (K.neg (sumK K F (allZ (2 * (2 * k) + 1 + 1) (2 * (2 * k) + 1 + 1 + 1)))) (sumK K F (allZ (2 * (2 * k) + 1 + 1) (2 * (2 * k) + 1 + 1 + 1))) :=
      congrArg (fun z => K.add z (sumK K F (allZ (2 * (2 * k) + 1 + 1) (2 * (2 * k) + 1 + 1 + 1)))) hre.symm
    rw [hs]
    exact DetChain.add_neg' K _
  cases ZMod.nozd (2 * (2 * k) + 1) hpr _ _ e2 with
  | inl h =>
    exfalso
    have := congrArg Subtype.val h
    -- (1 + 1).val = 2 ≠ 0
    have h2 : (K.add K.one K.one).val = 2 := by
      show md (2 * (2 * k) + 1 + 1) (md (2 * (2 * k) + 1 + 1) 1 + md (2 * (2 * k) + 1 + 1) 1) = 2
      rw [md_small _ 1 (Nat.succ_lt_succ (Nat.zero_lt_succ _))]
      exact md_small _ 2 (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _)))
    rw [h2] at this
    exact Nat.noConfusion this
  | inr h => exact h

end CMInert

#print axioms CMInert.sumK_app'
#print axioms CMInert.count_allZ
#print axioms CMInert.complete_allZ
#print axioms CMInert.sum_neg_fun
#print axioms CMInert.cub_neg
#print axioms CMInert.char_sum_cm
