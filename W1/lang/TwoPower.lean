/-
  lang/TwoPower — T43, cycle 12 (GL1 over ℚ, prime witnesses for the class 1 modulo 2^(k+1)).

    two_adic        every n ≥ 1 is 2^j · u with u odd
    neg_one_ne_one  in ℤ/p with p ≥ 3: −1 ≠ 1
    order_two_pow   p odd prime, x^(2^k) = −1 in ℤ/p  ⇒  2^(k+1) | p − 1
    prime_one_mod_two_pow   for every k a prime p with 2^(k+1) | p − 1 (least prime factor of 2^(2^k) + 1)
  The proof avoids orders: with p − 1 = 2^j u (u odd) and j ≤ k, y = x^(2^j) has y^u = 1 (Fermat) and
  y^(2^(k−j)) = −1, so 1 = (y^u)^(2^(k−j)) = (y^(2^(k−j)))^u = (−1)^u = −1.

  Lean 4 core only, proofs by hand, no axioms.
-/
import W1.lang.ZMod
import W1.ym.LinkIntegralZN

namespace TwoPower

open FTAChain ZMod

/-- `2^j` in ℕ by recursion. -/
def p2 : Nat → Nat
  | 0 => 1
  | j + 1 => 2 * p2 j

/-- Odd numbers: `2 v + 1`. -/
def Odd' (u : Nat) : Prop := ∃ v, u = 2 * v + 1

theorem two_adic : ∀ n, ∃ j u, n + 1 = p2 j * u ∧ Odd' u := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    -- n + 1 even or odd
    cases par n with
    | inl hodd =>
      obtain ⟨v, hv⟩ := hodd
      exact ⟨0, n + 1, (nzero_add' (n + 1)).symm, ⟨v, hv⟩⟩
    | inr heven =>
      obtain ⟨v, hv⟩ := heven
      -- n + 1 = 2 (v + 1), v < n
      have hn : n = 2 * v + 1 := Nat.succ.inj (hv.trans rfl)
      have hvn : v < n := by
        rw [hn, nmul_comm 2 v]
        exact Nat.lt_succ_of_le (Nat.le_add_left v (v * 1))
      obtain ⟨j, u, hju, hu⟩ := ih v hvn
      refine ⟨j + 1, u, ?_, hu⟩
      rw [hv, hju]
      show 2 * (p2 j * u) = 2 * p2 j * u
      rw [nmul_assoc]
where
  nzero_add' (a : Nat) : 1 * a = a := by rw [nmul_comm, nmul_one]
  par : ∀ n : Nat, (∃ v, n + 1 = 2 * v + 1) ∨ (∃ v, n + 1 = 2 * (v + 1))
    | 0 => Or.inl ⟨0, rfl⟩
    | n + 1 => by
      cases par n with
      | inl h => obtain ⟨v, hv⟩ := h; exact Or.inr ⟨v, by rw [hv]; rfl⟩
      | inr h => obtain ⟨v, hv⟩ := h; exact Or.inl ⟨v + 1, by rw [hv]⟩

theorem p2_add (a : Nat) : ∀ b, p2 (a + b) = p2 a * p2 b
  | 0 => (nmul_one _).symm
  | b + 1 => by
    show 2 * p2 (a + b) = p2 a * (2 * p2 b)
    rw [p2_add a b, ← nmul_assoc, nmul_comm 2 (p2 a), nmul_assoc]

theorem pwpow {R : Type} (K : DetChain.CRing R) (x : R) (a b : Nat) :
    Frobenius.pw K (Frobenius.pw K x a) b = Frobenius.pw K x (a * b) := LinkIntegralZN.pw_pow K x a b

theorem pwone {R : Type} (K : DetChain.CRing R) (n : Nat) : Frobenius.pw K K.one n = K.one :=
  LinkIntegralZN.pw_one K n

section Ring
variable (j0 : Nat)

local notation "Kp" => ZMod.ring (j0 + 1)

theorem one_val : ((ZMod.ring (j0 + 1)).one).val = 1 :=
  md_small (j0 + 1) 1 (Nat.succ_lt_succ (Nat.zero_lt_succ j0))

theorem negone_val : ((ZMod.ring (j0 + 1)).neg (ZMod.ring (j0 + 1)).one).val = j0 + 1 := by
  show md (j0 + 1) ((j0 + 1) * (md (j0 + 1) 1)) = j0 + 1
  rw [md_mul2' (j0 + 1), nmul_one]
  exact md_small (j0 + 1) (j0 + 1) (Nat.lt_succ_self _)
where
  md_mul2' (m : Nat) : md m (m * md m 1) = md m (m * 1) := by
    rw [nmul_comm, ← md_mul, nmul_comm]

/-- **In ℤ/p with p ≥ 3, −1 ≠ 1.** -/
theorem neg_one_ne_one (h : 1 ≤ j0) : (ZMod.ring (j0 + 1)).neg (ZMod.ring (j0 + 1)).one ≠ (ZMod.ring (j0 + 1)).one := by
  intro e
  have := congrArg Subtype.val e
  rw [negone_val, one_val] at this
  have e0 : j0 = 0 := Nat.succ.inj this
  rw [e0] at h
  exact Nat.not_succ_le_zero 0 h

theorem negone_sq' : (ZMod.ring (j0 + 1)).mul ((ZMod.ring (j0 + 1)).neg (ZMod.ring (j0 + 1)).one)
    ((ZMod.ring (j0 + 1)).neg (ZMod.ring (j0 + 1)).one) = (ZMod.ring (j0 + 1)).one := by
  rw [DetChain.neg_mul_left, (ZMod.ring (j0 + 1)).one_mul, DetChain.neg_neg']

theorem negone_odd' : ∀ v, Frobenius.pw (ZMod.ring (j0 + 1)) ((ZMod.ring (j0 + 1)).neg (ZMod.ring (j0 + 1)).one) (2 * v + 1)
    = (ZMod.ring (j0 + 1)).neg (ZMod.ring (j0 + 1)).one
  | 0 => (ZMod.ring (j0 + 1)).one_mul _
  | v + 1 => by
    show (ZMod.ring (j0 + 1)).mul ((ZMod.ring (j0 + 1)).mul (Frobenius.pw (ZMod.ring (j0 + 1)) _ (2 * v + 1)) _) _ = _
    rw [negone_odd' v, (ZMod.ring (j0 + 1)).mul_assoc, negone_sq', (ZMod.ring (j0 + 1)).mul_comm, (ZMod.ring (j0 + 1)).one_mul]

theorem p2_succ_form : ∀ k, ∃ r, p2 k = r + 1
  | 0 => ⟨0, rfl⟩
  | k + 1 => by
    obtain ⟨r, hr⟩ := p2_succ_form k
    exact ⟨2 * r + 1, by show 2 * p2 k = 2 * r + 1 + 1; rw [hr]; rfl⟩

/-- **p odd prime, x^(2^k) = −1 in ℤ/p ⇒ 2^(k+1) | p − 1** (p − 1 = j0 + 1). -/
theorem order_two_pow (h1 : 1 ≤ j0) (hpr : ∀ d, Dv d (j0 + 1 + 1) → d = 1 ∨ d = j0 + 1 + 1)
    (x : Zp (j0 + 1)) (k : Nat)
    (hx : Frobenius.pw (ZMod.ring (j0 + 1)) x (p2 k) = (ZMod.ring (j0 + 1)).neg (ZMod.ring (j0 + 1)).one) :
    Dv (p2 (k + 1)) (j0 + 1) := by
  -- x ≠ 0
  have hx0 : x ≠ (ZMod.ring (j0 + 1)).zero := fun e => by
    obtain ⟨r, hr⟩ := p2_succ_form k
    rw [e, hr] at hx
    have h0 : Frobenius.pw (ZMod.ring (j0 + 1)) (ZMod.ring (j0 + 1)).zero (r + 1) = (ZMod.ring (j0 + 1)).zero :=
      DetChain.mul_zero (ZMod.ring (j0 + 1)) _
    rw [h0] at hx
    have := congrArg Subtype.val hx
    rw [negone_val] at this
    exact Nat.noConfusion this
  have hF := ZMod.unit_pow j0 hpr x hx0
  obtain ⟨j, u, hju, hu⟩ := two_adic j0
  cases Nat.lt_or_ge k j with
  | inl hkj =>
    obtain ⟨i, hi⟩ := Nat.le.dest hkj
    refine ⟨p2 i * u, ?_⟩
    rw [hju, ← hi, p2_add, nmul_comm (p2 (k + 1)) (p2 i), nmul_assoc, nmul_comm (p2 (k + 1)) u, ← nmul_assoc]
  | inr hjk =>
    obtain ⟨i, hi⟩ := Nat.le.dest hjk
    exfalso
    apply neg_one_ne_one j0 h1
    have hyu : Frobenius.pw (ZMod.ring (j0 + 1)) (Frobenius.pw (ZMod.ring (j0 + 1)) x (p2 j)) u = (ZMod.ring (j0 + 1)).one := by
      rw [pwpow (ZMod.ring (j0 + 1)), ← hju]; exact hF
    have hyi : Frobenius.pw (ZMod.ring (j0 + 1)) (Frobenius.pw (ZMod.ring (j0 + 1)) x (p2 j)) (p2 i)
        = (ZMod.ring (j0 + 1)).neg (ZMod.ring (j0 + 1)).one := by
      rw [pwpow (ZMod.ring (j0 + 1)), ← p2_add, hi]; exact hx
    obtain ⟨v, hv⟩ := hu
    have e1 : Frobenius.pw (ZMod.ring (j0 + 1)) (Frobenius.pw (ZMod.ring (j0 + 1)) (Frobenius.pw (ZMod.ring (j0 + 1)) x (p2 j)) u) (p2 i)
        = Frobenius.pw (ZMod.ring (j0 + 1)) (Frobenius.pw (ZMod.ring (j0 + 1)) (Frobenius.pw (ZMod.ring (j0 + 1)) x (p2 j)) (p2 i)) u := by
      rw [pwpow (ZMod.ring (j0 + 1)) (Frobenius.pw (ZMod.ring (j0 + 1)) x (p2 j)) u (p2 i),
        pwpow (ZMod.ring (j0 + 1)) (Frobenius.pw (ZMod.ring (j0 + 1)) x (p2 j)) (p2 i) u, nmul_comm u (p2 i)]
    rw [hyu, hyi, pwone (ZMod.ring (j0 + 1)), hv, negone_odd'] at e1
    exact e1.symm

end Ring

/-- Residues multiply and add as numbers. -/
theorem mk_mul (m a b : Nat) : (ZMod.ring m).mul (mk m a) (mk m b) = mk m (a * b) :=
  Subtype.ext (by show md m (md m a * md m b) = md m (a * b); rw [← md_mul2])

theorem mk_add_one (m a : Nat) : (ZMod.ring m).add (mk m a) (ZMod.ring m).one = mk m (a + 1) :=
  Subtype.ext (by show md m (md m a + md m 1) = md m (a + 1); rw [← md_add2])

theorem pw_mk_two (m : Nat) : ∀ e, Frobenius.pw (ZMod.ring m) (mk m 2) e = mk m (p2 e)
  | 0 => rfl
  | e + 1 => by
    show (ZMod.ring m).mul (Frobenius.pw (ZMod.ring m) (mk m 2) e) (mk m 2) = mk m (2 * p2 e)
    rw [pw_mk_two m e, mk_mul, nmul_comm]

/-- **Prime witnesses for the class 1 modulo 2^(k+1)**: for every k there is a prime p = l + 2 with
    2^(k+1) | p − 1 (p is the least prime factor of 2^(2^k) + 1). -/
theorem prime_one_mod_two_pow (k : Nat) :
    ∃ l, (∀ e, Dv e (l + 1 + 1) → e = 1 ∨ e = l + 1 + 1) ∧ Dv (p2 (k + 1)) (l + 1) := by
  obtain ⟨r, hr⟩ := p2_succ_form (p2 k)
  obtain ⟨l, hl, hmin⟩ := lp_exists r
  have hpr := lp_prime (r + 1 + 1) l hl hmin
  -- p ≠ 2: 2^(2^k) + 1 is odd
  have h1 : 1 ≤ l := by
    cases l with
    | succ l' => exact Nat.succ_le_succ (Nat.zero_le l')
    | zero =>
      exfalso
      obtain ⟨s', hs'⟩ := p2_succ_form k
      -- 2 | 2^(2^k) = 2 · 2^(2^k − 1)
      have h2 : Dv 2 (p2 (p2 k)) := ⟨p2 s', by rw [hs']; show 2 * p2 s' = p2 s' * 2; exact nmul_comm 2 (p2 s')⟩
      rw [hr] at h2
      exact dv_one_absurd 0 (dv_sub 1 (r + 1) 1 h2 hl)
  refine ⟨l, hpr, ?_⟩
  -- in ℤ/p: (mk 2)^(2^k) + 1 = 0
  have hz : (ZMod.ring (l + 1)).add (Frobenius.pw (ZMod.ring (l + 1)) (mk (l + 1) 2) (p2 k)) (ZMod.ring (l + 1)).one
      = (ZMod.ring (l + 1)).zero := by
    rw [pw_mk_two, mk_add_one, hr]
    exact Subtype.ext (dv_md_zero (l + 1) _ hl)
  have hx : Frobenius.pw (ZMod.ring (l + 1)) (mk (l + 1) 2) (p2 k) = (ZMod.ring (l + 1)).neg (ZMod.ring (l + 1)).one :=
    DetChain.neg_unique (ZMod.ring (l + 1)) _ _ hz
  exact order_two_pow l h1 hpr (mk (l + 1) 2) k hx


end TwoPower

#print axioms TwoPower.two_adic
#print axioms TwoPower.p2_add
#print axioms TwoPower.pwpow
#print axioms TwoPower.pwone
#print axioms TwoPower.one_val
#print axioms TwoPower.negone_val
#print axioms TwoPower.neg_one_ne_one
#print axioms TwoPower.negone_sq'
#print axioms TwoPower.negone_odd'
#print axioms TwoPower.p2_succ_form
#print axioms TwoPower.order_two_pow
#print axioms TwoPower.mk_mul
#print axioms TwoPower.mk_add_one
#print axioms TwoPower.pw_mk_two
#print axioms TwoPower.prime_one_mod_two_pow
