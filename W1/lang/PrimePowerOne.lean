/-
  lang/PrimePowerOne — T43, cycle 16 (GL1 over ℚ): for every prime q and e ≥ 1, a prime p ≡ 1 (mod q^e).

  y = q^(q^s) (e = s + 1), N = 1 + y + … + y^(q−1), p = least prime factor of N, x = residue of q in ℤ/p.
    prime_dvd_pow     r prime, r | q^e, q prime ⇒ r = q
    proper_div        d · k = q^(s+1), k ≥ 2 ⇒ d | q^s
    prime_one_mod_pow q prime ⇒ ∃ prime p with q^(s+1) | p − 1
  (x^(q^s))^q = 1 by the geometric sum, x^(q^s) ≠ 1 since N ≡ 1 (mod q), so ord(x) = q^(s+1) and it divides
  p − 1. Checked first for q = 2, 3, 5, 7, e ≤ 3 (e.g. 3597751 ≡ 1 mod 125).

  Lean 4 core only, proofs by hand, no axioms.
-/
import W1.lang.PrimeOneModQ

namespace PrimePowerOne

open FTAChain ZMod TwoPower Order PrimeOneModQ

/-- `r | q^e` with `r, q` prime gives `r = q`. -/
theorem prime_dvd_pow (j t : Nat) (hr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1)
    (hq : ∀ d, Dv d (t + 1 + 1) → d = 1 ∨ d = t + 1 + 1) :
    ∀ e, Dv (j + 1 + 1) ((t + 1 + 1) ^ e) → j + 1 + 1 = t + 1 + 1
  | 0, h => absurd h (dv_one_absurd j)
  | e + 1, h => by
    -- q^(e+1) = (t+1+1) * q^e ... use Euclid with q^e * q
    have h' : Dv (j + 1 + 1) ((t + 1) + 1) ∨ Dv (j + 1 + 1) ((t + 1 + 1) ^ e) := by
      have hh : Dv (j + 1 + 1) (((t + 1) + 1) * (t + 1 + 1) ^ e) := by
        rw [nmul_comm]; exact h
      exact euclid_core j (t + 1) _ hr hh
    cases h' with
    | inl hq' =>
      cases hq (j + 1 + 1) hq' with
      | inl h1 => exact absurd (Nat.succ.inj h1) (Nat.noConfusion)
      | inr h2 => exact h2
    | inr he => exact prime_dvd_pow j t hr hq e he

theorem pow_succ' (a n : Nat) : a ^ (n + 1) = a ^ n * a := rfl

/-- A proper divisor of `q^(s+1)` divides `q^s`. -/
theorem proper_div (t s d k' : Nat) (hq : ∀ d, Dv d (t + 1 + 1) → d = 1 ∨ d = t + 1 + 1)
    (h : d * (k' + 1 + 1) = (t + 1 + 1) ^ (s + 1)) : Dv d ((t + 1 + 1) ^ s) := by
  obtain ⟨l, hl, hmin⟩ := lp_exists k'
  have hpr := lp_prime _ l hl hmin
  have hk : Dv (k' + 1 + 1) ((t + 1 + 1) ^ (s + 1)) := ⟨d, by rw [← h, nmul_comm]⟩
  have hrq : l + 1 + 1 = t + 1 + 1 := prime_dvd_pow l t hpr hq (s + 1) (dv_trans _ _ _ hl hk)
  obtain ⟨c, hc⟩ := hl
  rw [hrq] at hc
  -- d (c q) = q^s q  ⇒  d c = q^s
  have e : (t + 1 + 1) * (d * c) = (t + 1 + 1) * (t + 1 + 1) ^ s := by
    rw [nmul_comm (t + 1 + 1) ((t + 1 + 1) ^ s), ← pow_succ', ← h, hc, nmul_comm c, ← nmul_assoc,
      nmul_comm (t + 1 + 1) d, nmul_assoc]
  have e' := Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ (t + 1)) e
  exact ⟨c, by rw [← e', nmul_comm]⟩

/-- **Primes ≡ 1 (mod q^(s+1))** for every prime q = t + 2 and every s. -/
theorem prime_one_mod_pow (t s : Nat) (hq : ∀ d, Dv d (t + 1 + 1) → d = 1 ∨ d = t + 1 + 1) :
    ∃ l, (∀ e, Dv e (l + 1 + 1) → e = 1 ∨ e = l + 1 + 1) ∧ Dv ((t + 1 + 1) ^ (s + 1)) (l + 1) := by
  obtain ⟨w, hw⟩ := pow_succ_form (t + 1) s
  obtain ⟨Y, hY⟩ := pow_succ_form (t + 1) ((t + 1 + 1) ^ s)
  obtain ⟨r, hr⟩ := pow_succ_form Y t
  obtain ⟨v, hv⟩ := pow_succ_form (t + 1) w
  -- y = q^(q^s), M = gs y (t+1) = M' + 1
  have hM : gs ((t + 1 + 1) ^ (t + 1 + 1) ^ s) (t + 1) = (gs ((t + 1 + 1) ^ (t + 1 + 1) ^ s) t + r) + 1 := by
    show gs _ t + ((t + 1 + 1) ^ (t + 1 + 1) ^ s) ^ t = _
    rw [hY, hr]; rfl
  have hy : (t + 1 + 1) ^ (t + 1 + 1) ^ s = (t + 1 + 1) ^ w * (t + 1 + 1) := by rw [hw]; rfl
  -- N = 1 + q · Q, Q = q^w (M' + 1) = Q' + 1
  have hQ : (t + 1 + 1) ^ w * ((gs ((t + 1 + 1) ^ (t + 1 + 1) ^ s) t + r) + 1)
      = ((v + 1) * (gs ((t + 1 + 1) ^ (t + 1 + 1) ^ s) t + r) + v) + 1 := by
    rw [hv, nleft_distrib, nmul_one]
    rfl
  have hN : gs ((t + 1 + 1) ^ (t + 1 + 1) ^ s) (t + 1 + 1)
      = 1 + (t + 1 + 1) * (((v + 1) * (gs ((t + 1 + 1) ^ (t + 1 + 1) ^ s) t + r) + v) + 1) := by
    have hyM : ∀ Mx, (t + 1 + 1) ^ (t + 1 + 1) ^ s * Mx = (t + 1 + 1) * ((t + 1 + 1) ^ w * Mx) := fun Mx => by
      rw [hy, nmul_comm ((t + 1 + 1) ^ w) (t + 1 + 1), nmul_assoc]
    rw [geomN, hM, hyM, hQ]
  have hNi : gs ((t + 1 + 1) ^ (t + 1 + 1) ^ s) (t + 1 + 1)
      = ((t + 1 + 1) * ((v + 1) * (gs ((t + 1 + 1) ^ (t + 1 + 1) ^ s) t + r) + v) + t + 1) + 1 + 1 := by
    rw [hN, nleft_distrib, nmul_one, Nat.add_comm 1]
    rfl
  obtain ⟨l, hl, hmin⟩ := lp_exists ((t + 1 + 1) * ((v + 1) * (gs ((t + 1 + 1) ^ (t + 1 + 1) ^ s) t + r) + v) + t + 1)
  rw [← hNi] at hl hmin
  have hpr := lp_prime _ l hl hmin
  refine ⟨l, hpr, ?_⟩
  let K := ZMod.ring (l + 1)
  let x := mk (l + 1) (t + 1 + 1)
  have hX : Frobenius.pw K x ((t + 1 + 1) ^ s) = mk (l + 1) ((t + 1 + 1) ^ (t + 1 + 1) ^ s) := mk_pow _ _ _
  have hS : YMChain.sumK K (Frobenius.pw K (Frobenius.pw K x ((t + 1 + 1) ^ s))) (LinkIntegralZN.rng (t + 1 + 1)) = K.zero := by
    rw [hX, mk_geom]; exact Subtype.ext (dv_md_zero (l + 1) _ hl)
  have hXq : Frobenius.pw K (Frobenius.pw K x ((t + 1 + 1) ^ s)) (t + 1 + 1) = K.one := by
    have g := geom_ring K (Frobenius.pw K x ((t + 1 + 1) ^ s)) (t + 1 + 1)
    rw [hS, DetChain.mul_zero] at g
    have h' : K.add (K.add (Frobenius.pw K (Frobenius.pw K x ((t + 1 + 1) ^ s)) (t + 1 + 1)) (K.neg K.one)) K.one
        = K.add K.zero K.one := congrArg (fun z => K.add z K.one) g.symm
    rw [K.add_assoc, DetChain.add_neg' K K.one, DetChain.add_zero', K.zero_add] at h'
    exact h'
  have hxfull : Frobenius.pw K x ((t + 1 + 1) ^ (s + 1)) = K.one := by
    rw [pow_succ', ← pwpow K x]; exact hXq
  -- X ≠ 1
  have hX1 : Frobenius.pw K x ((t + 1 + 1) ^ s) ≠ K.one := fun e => by
    rw [e] at hS
    have hq1 : YMChain.sumK K (Frobenius.pw K K.one) (LinkIntegralZN.rng (t + 1 + 1)) = mk (l + 1) (t + 1 + 1) := by
      have := mk_geom (l + 1) 1 (t + 1 + 1)
      have one_eq : mk (l + 1) 1 = K.one := rfl
      rw [one_eq] at this
      rw [this]
      exact congrArg (mk (l + 1)) (gs_one (t + 1 + 1))
    rw [hq1] at hS
    have hdq : Dv (l + 1 + 1) (t + 1 + 1) := md_zero_dv (l + 1) _ (congrArg Subtype.val hS)
    cases hq (l + 1 + 1) hdq with
    | inl h1 => exact Nat.noConfusion (Nat.succ.inj h1)
    | inr hpq =>
      have hdN : Dv (l + 1 + 1) (1 + (t + 1 + 1) * (((v + 1) * (gs ((t + 1 + 1) ^ (t + 1 + 1) ^ s) t + r) + v) + 1)) := by
        rw [← hN]; exact hl
      have hdqM : Dv (l + 1 + 1) ((t + 1 + 1) * (((v + 1) * (gs ((t + 1 + 1) ^ (t + 1 + 1) ^ s) t + r) + v) + 1)) := by
        rw [hpq]; exact ⟨_, nmul_comm _ _⟩
      rw [Nat.add_comm 1 ((t + 1 + 1) * (((v + 1) * (gs ((t + 1 + 1) ^ (t + 1 + 1) ^ s) t + r) + v) + 1))] at hdN
      exact dv_one_absurd l (dv_sub (l + 1) _ 1 hdqM hdN)
  -- the order of x is q^(s+1)
  obtain ⟨n, hn⟩ := pow_succ_form (t + 1) (s + 1)
  rw [hn] at hxfull
  obtain ⟨d, hd, hdmin⟩ := ord_exists K x n hxfull
  obtain ⟨c, hc⟩ := ord_dvd K x d hd hdmin (n + 1) hxfull
  have hdq : d + 1 = (t + 1 + 1) ^ (s + 1) := by
    cases c with
    | zero => rw [nzero_mul] at hc; exact absurd hc (Nat.noConfusion)
    | succ c =>
      cases c with
      | zero => rw [hn, hc]; exact (nzero_add' (d + 1)).symm
      | succ c =>
        exfalso
        apply hX1
        have hpd := proper_div t s (d + 1) c hq (by rw [hn, hc, nmul_comm])
        obtain ⟨m', hm'⟩ := hpd
        rw [hm']
        exact pw_qe K x (d + 1) 0 hd m'
  have hx0 : x ≠ K.zero := fun e => by
    rw [e] at hd
    have h0 : Frobenius.pw K K.zero (d + 1) = K.zero := DetChain.mul_zero K _
    rw [h0] at hd
    have := congrArg Subtype.val hd
    rw [one_val l] at this
    exact Nat.noConfusion this
  have hp1 := ZMod.unit_pow l hpr x hx0
  have := ord_dvd K x d hd hdmin (l + 1) hp1
  rw [hdq] at this
  exact this
where
  nzero_add' (a : Nat) : 1 * a = a := by rw [nmul_comm, nmul_one]

end PrimePowerOne

#print axioms PrimePowerOne.prime_dvd_pow
#print axioms PrimePowerOne.pow_succ'
#print axioms PrimePowerOne.proper_div
#print axioms PrimePowerOne.prime_one_mod_pow
