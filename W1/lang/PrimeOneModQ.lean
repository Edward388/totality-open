/-
  lang/PrimeOneModQ — T43, cycle 15 (GL1 over ℚ): for every prime q a prime p ≡ 1 (mod q).

  N = 1 + q + … + q^(q−1); p = least prime factor of N.
    geomN          N = 1 + q · M  (so q ∤ N and p ≠ q)
    mk_pow, mk_geom   residues: (mk q)^i = mk (q^i), Σ_{i<q} (mk q)^i = mk N = 0 in ℤ/p
    geom_ring      (x − 1) Σ_{i<n} x^i = x^n − 1 in any commutative ring
    prime_one_mod_q   q prime ⇒ ∃ prime p with q | p − 1
  Checked first: least prime factors 3, 13, 11, 29, 15797, 53 for q = 2, 3, 5, 7, 11, 13, each ≡ 1 (mod q).

  Lean 4 core only, proofs by hand, no axioms.
-/
import W1.lang.Order

namespace PrimeOneModQ

open FTAChain ZMod TwoPower Order

/-- `Σ_{i<n} q^i` in ℕ. -/
def gs (q : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => gs q n + q ^ n

/-- `Σ_{i<n+1} q^i = 1 + q · Σ_{i<n} q^i`. -/
theorem geomN (q : Nat) : ∀ n, gs q (n + 1) = 1 + q * gs q n
  | 0 => by show 0 + q ^ 0 = 1 + q * 0; rfl
  | n + 1 => by
    show gs q (n + 1) + q ^ (n + 1) = 1 + q * (gs q n + q ^ n)
    rw [geomN q n, nleft_distrib, nadd_assoc, nmul_comm q (q ^ n)]
    rfl

theorem mk_pow (m a : Nat) : ∀ e, Frobenius.pw (ZMod.ring m) (mk m a) e = mk m (a ^ e)
  | 0 => rfl
  | e + 1 => by
    show (ZMod.ring m).mul (Frobenius.pw (ZMod.ring m) (mk m a) e) (mk m a) = mk m (a ^ e * a)
    rw [mk_pow m a e, mk_mul]

theorem mk_add (m a b : Nat) : (ZMod.ring m).add (mk m a) (mk m b) = mk m (a + b) :=
  Subtype.ext (by show md m (md m a + md m b) = md m (a + b); rw [← md_add2])

theorem mk_geom (m q : Nat) : ∀ n, YMChain.sumK (ZMod.ring m) (Frobenius.pw (ZMod.ring m) (mk m q)) (LinkIntegralZN.rng n)
    = mk m (gs q n)
  | 0 => rfl
  | n + 1 => by
    show YMChain.sumK (ZMod.ring m) (Frobenius.pw (ZMod.ring m) (mk m q)) (LinkIntegralZN.rng n ++ [n]) = mk m (gs q n + q ^ n)
    rw [LinkIntegralZN.sumK_app, mk_geom m q n]
    show (ZMod.ring m).add (mk m (gs q n)) ((ZMod.ring m).add (Frobenius.pw (ZMod.ring m) (mk m q) n) (ZMod.ring m).zero) = _
    rw [DetChain.add_zero', mk_pow, mk_add]

theorem gs_one : ∀ n, gs 1 n = n
  | 0 => rfl
  | n + 1 => by show gs 1 n + 1 ^ n = n + 1; rw [gs_one n, Nat.one_pow]

theorem geom_ring {R : Type} (K : DetChain.CRing R) (x : R) (n : Nat) :
    K.mul (K.add x (K.neg K.one)) (YMChain.sumK K (Frobenius.pw K x) (LinkIntegralZN.rng n))
      = K.add (Frobenius.pw K x n) (K.neg K.one) := by
  have e := LinkIntegralZN.geom_shift K x n
  rw [DetChain.right_distrib, e, DetChain.neg_mul_left, K.one_mul, K.add_comm (YMChain.sumK K _ _),
    K.add_assoc, K.add_neg, DetChain.add_zero']

theorem pow_succ_form (q' : Nat) : ∀ t, ∃ r, (q' + 1) ^ t = r + 1
  | 0 => ⟨0, rfl⟩
  | t + 1 => by
    obtain ⟨r, hr⟩ := pow_succ_form q' t
    refine ⟨r * (q' + 1) + q', ?_⟩
    show (q' + 1) ^ t * (q' + 1) = r * (q' + 1) + q' + 1
    rw [hr, nright_distrib, nmul_comm 1 (q' + 1), nmul_one, nadd_assoc]

/-- **Primes ≡ 1 (mod q)** for every prime q = t + 2. -/
theorem prime_one_mod_q (t : Nat) (hq : ∀ d, Dv d (t + 1 + 1) → d = 1 ∨ d = t + 1 + 1) :
    ∃ l, (∀ e, Dv e (l + 1 + 1) → e = 1 ∨ e = l + 1 + 1) ∧ Dv (t + 1 + 1) (l + 1) := by
  -- N = gs q q = 1 + q · M, M = gs q (t+1) = M' + 1
  obtain ⟨r, hr⟩ := pow_succ_form (t + 1) t
  have hM : gs (t + 1 + 1) (t + 1) = (gs (t + 1 + 1) t + r) + 1 := by
    show gs (t + 1 + 1) t + (t + 1 + 1) ^ t = _
    rw [hr]
    rfl
  have hN : gs (t + 1 + 1) (t + 1 + 1) = 1 + (t + 1 + 1) * ((gs (t + 1 + 1) t + r) + 1) := by
    rw [geomN, hM]
  -- N = i + 2 with i = q (M' ) + t + 1
  have hNi : gs (t + 1 + 1) (t + 1 + 1) = ((t + 1 + 1) * (gs (t + 1 + 1) t + r) + t + 1) + 1 + 1 := by
    rw [hN, nleft_distrib, nmul_one, Nat.add_comm 1]
    rfl
  obtain ⟨l, hl, hmin⟩ := lp_exists ((t + 1 + 1) * (gs (t + 1 + 1) t + r) + t + 1)
  rw [← hNi] at hl hmin
  have hpr := lp_prime _ l hl hmin
  refine ⟨l, hpr, ?_⟩
  -- in ℤ/p, x = residue of q
  let K := ZMod.ring (l + 1)
  let x := mk (l + 1) (t + 1 + 1)
  have hS : YMChain.sumK K (Frobenius.pw K x) (LinkIntegralZN.rng (t + 1 + 1)) = K.zero := by
    rw [mk_geom]; exact Subtype.ext (dv_md_zero (l + 1) _ hl)
  have hxq : Frobenius.pw K x (t + 1 + 1) = K.one := by
    have g := geom_ring K x (t + 1 + 1)
    rw [hS, DetChain.mul_zero] at g
    have := congrArg (fun z => K.add z K.one) g.symm
    have h' : K.add (K.add (Frobenius.pw K x (t + 1 + 1)) (K.neg K.one)) K.one = K.add K.zero K.one := this
    rw [K.add_assoc, DetChain.add_neg' K K.one, DetChain.add_zero', K.zero_add] at h'
    exact h'
  -- p ≠ q: p | N = 1 + q M and p | q would give p | 1
  have hx1 : x ≠ K.one := fun e => by
    have hS1 : YMChain.sumK K (Frobenius.pw K K.one) (LinkIntegralZN.rng (t + 1 + 1)) = K.zero := by
      rw [← e]; exact hS
    -- Σ_{i<q} 1 = mk q
    have hq1 : YMChain.sumK K (Frobenius.pw K K.one) (LinkIntegralZN.rng (t + 1 + 1)) = mk (l + 1) (t + 1 + 1) := by
      have := mk_geom (l + 1) 1 (t + 1 + 1)
      have one_eq : mk (l + 1) 1 = K.one := rfl
      rw [one_eq] at this
      rw [this]
      exact congrArg (mk (l + 1)) (gs_one (t + 1 + 1))
    rw [hq1] at hS1
    have hdq : Dv (l + 1 + 1) (t + 1 + 1) := md_zero_dv (l + 1) _ (congrArg Subtype.val hS1)
    cases hq (l + 1 + 1) hdq with
    | inl h1 => exact Nat.noConfusion (Nat.succ.inj h1)
    | inr hpq =>
      -- p = q divides N − 1 = q M, and N
      have hdN : Dv (l + 1 + 1) (1 + (t + 1 + 1) * ((gs (t + 1 + 1) t + r) + 1)) := by rw [← hN]; exact hl
      have hdqM : Dv (l + 1 + 1) ((t + 1 + 1) * ((gs (t + 1 + 1) t + r) + 1)) := by
        rw [hpq]; exact ⟨(gs (t + 1 + 1) t + r) + 1, nmul_comm _ _⟩
      rw [Nat.add_comm 1 ((t + 1 + 1) * ((gs (t + 1 + 1) t + r) + 1))] at hdN
      exact dv_one_absurd l (dv_sub (l + 1) _ 1 hdqM hdN)
  -- order of x is q
  obtain ⟨d, hd, hdmin⟩ := ord_exists K x (t + 1) hxq
  have hdq : Dv (d + 1) (t + 1 + 1) := ord_dvd K x d hd hdmin (t + 1 + 1) hxq
  have hd' : d + 1 = t + 1 + 1 := by
    cases hq (d + 1) hdq with
    | inr h => exact h
    | inl h =>
      have h0 : d = 0 := Nat.succ.inj h
      rw [h0] at hd
      exact absurd (by have := hd; show x = K.one; rw [← K.one_mul x]; exact this) hx1
  -- x ≠ 0, so x^(p−1) = 1, and the order divides p − 1
  have hx0 : x ≠ K.zero := fun e => by
    rw [e] at hxq
    have h0 : Frobenius.pw K K.zero (t + 1 + 1) = K.zero := DetChain.mul_zero K _
    rw [h0] at hxq
    have := congrArg Subtype.val hxq
    rw [one_val l] at this
    exact Nat.noConfusion this
  have hp1 := ZMod.unit_pow l hpr x hx0
  have := ord_dvd K x d hd hdmin (l + 1) hp1
  rw [hd'] at this
  exact this

end PrimeOneModQ

#print axioms PrimeOneModQ.geomN
#print axioms PrimeOneModQ.mk_pow
#print axioms PrimeOneModQ.mk_add
#print axioms PrimeOneModQ.mk_geom
#print axioms PrimeOneModQ.gs_one
#print axioms PrimeOneModQ.geom_ring
#print axioms PrimeOneModQ.pow_succ_form
#print axioms PrimeOneModQ.prime_one_mod_q
