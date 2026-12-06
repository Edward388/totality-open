/-
  lang/EisenNorm — T43, cycle 38: every prime p ≡ 1 (mod 3) is u² + 3v² (the norm form of ℤ[√−3] ⊂ ℤ[ω]).

  p = J + 2 prime, 3 | p − 1, z² = −3 in 𝔽_p (Eisen.split_neg3). Thue's grid (TwoSquares, Pigeon) gives two points with
  a + z b ≡ a' + z b'; with u = |a − a'|, v = |b − b'|:
    sq3_zero      X = zY, z² = −3 ⇒ X² + 3Y² = 0
    core3         p | u² + 3v², 0 < u² + 3v² < 4p
    mult_cases    p | n, 0 < n < 4p ⇒ n ∈ {p, 2p, 3p}
    case3         u² + 3v² = 3p ⇒ 3 | u and v² + 3(u/3)² = p
    case2_absurd  u² + 3v² = 2p is impossible for odd p (u ≡ v mod 2 and then 4 | u² + 3v²)
    eisen_norm    ∃ u v, u² + 3v² = p
  With Eisen: an odd prime p > 3 is u² + 3v² iff p ≡ 1 (mod 3) — the split primes of ℤ[ω] are norms, the input of
  the Hecke character of ℚ(√−3) at split primes.

  Lean 4 core only, proofs by hand (lib_nat, lib_ring, LibGcd from lib_shared), no axioms.
-/
import W1.lang.Eisen
import W1.lang.TwoSquares
import W1.lib.Gcd
import W1.lang.PrimRoot
import W1.QRChain

namespace EisenNorm

open FTAChain ZMod YMChain Pigeon QRChain

variable (m : Nat)

theorem sq3_zero (X Y z : Zp m) (hz : (ring m).mul z z = (ring m).neg ((ring m).add (ring m).one ((ring m).add (ring m).one (ring m).one)))
    (h : X = (ring m).mul z Y) : (ring m).add ((ring m).mul X X) ((ring m).mul ((ring m).add (ring m).one ((ring m).add (ring m).one (ring m).one)) ((ring m).mul Y Y)) = (ring m).zero := by
  rw [h]
  have e : (ring m).add ((ring m).mul ((ring m).mul z Y) ((ring m).mul z Y)) ((ring m).mul ((ring m).add (ring m).one ((ring m).add (ring m).one (ring m).one)) ((ring m).mul Y Y))
      = (ring m).mul ((ring m).add ((ring m).mul z z) ((ring m).add (ring m).one ((ring m).add (ring m).one (ring m).one))) ((ring m).mul Y Y) := by lib_ring
  rw [e, hz, DetChain.add_neg', DetChain.zero_mul']

theorem three_mk : (ring m).add (ring m).one ((ring m).add (ring m).one (ring m).one) = mk m 3 := by
  show (ring m).add (mk m 1) ((ring m).add (mk m 1) (mk m 1)) = mk m 3
  rw [PrimeOneModQ.mk_add, PrimeOneModQ.mk_add]

theorem core3 (z : Zp m) (hz : (ring m).mul z z = (ring m).neg ((ring m).add (ring m).one ((ring m).add (ring m).one (ring m).one))) (k a b a' b' : Nat)
    (hk : k * k < m + 1) (ha : a ≤ k) (hb : b ≤ k) (ha' : a' ≤ k) (hb' : b' ≤ k) (hne : (a, b) ≠ (a', b'))
    (hc : (ring m).add (mk m a) ((ring m).mul z (mk m b)) = (ring m).add (mk m a') ((ring m).mul z (mk m b'))) :
    ∃ u v, Dv (m + 1) (u * u + 3 * (v * v)) ∧ 0 < u * u + 3 * (v * v) ∧ u * u + 3 * (v * v) < 4 * (m + 1) := by
  match Thue.dist_exists a a', Thue.dist_exists b' b with
  | ⟨u, hu⟩, ⟨v, hv⟩ =>
    refine ⟨u, v, ?_, ?_, ?_⟩
    · have hX := Thue.shift_eq (ring m) _ _ _ _ z hc
      have hs := sq3_zero m _ _ z hz hX
      rw [Thue.diff_sq m a a' u hu, Thue.diff_sq m b' b v hv, three_mk, TwoPower.mk_mul, TwoPower.mk_mul,
        TwoPower.mk_mul, PrimeOneModQ.mk_add] at hs
      exact md_zero_dv m _ (congrArg Subtype.val hs)
    · cases Nat.eq_zero_or_pos (u * u + 3 * (v * v)) with
      | inr h => exact h
      | inl h =>
        exfalso
        have hu0 : u * u = 0 := Nat.eq_zero_of_le_zero (h ▸ Nat.le_add_right (u * u) (3 * (v * v)))
        have hv3 : 3 * (v * v) = 0 := Nat.eq_zero_of_le_zero (h ▸ Nat.le_add_left (3 * (v * v)) (u * u))
        have hv0 : v * v = 0 := by
          cases hvv : v * v with
          | zero => rfl
          | succ w => rw [hvv] at hv3; exact Nat.noConfusion hv3
        have u0 := Thue.zero_of_sq u hu0
        have v0 := Thue.zero_of_sq v hv0
        apply hne
        have ea : a = a' := by
          cases hu with
          | inl e => rw [e, u0]; rfl
          | inr e => rw [e, u0]; rfl
        have eb : b = b' := by
          cases hv with
          | inl e => rw [e, v0]; rfl
          | inr e => rw [e, v0]; rfl
        rw [ea, eb]
    · have uk := Thue.dist_le a a' u k ha ha' hu
      have vk := Thue.dist_le b' b v k hb' hb hv
      have hu2 : u * u < m + 1 := Nat.lt_of_le_of_lt (Nat.mul_le_mul uk uk) hk
      have hv2 : v * v < m + 1 := Nat.lt_of_le_of_lt (Nat.mul_le_mul vk vk) hk
      have e1 : u * u + 3 * (v * v) = u * u + v * v + v * v + v * v := by lib_nat
      have e2 : 4 * (m + 1) = (m + 1) + (m + 1) + (m + 1) + (m + 1) := by lib_nat
      rw [e1, e2]
      exact Nat.add_lt_add (Nat.add_lt_add (Nat.add_lt_add hu2 hv2) hv2) hv2

theorem mult_cases (n : Nat) (h : Dv (m + 1) n) (h0 : 0 < n) (h4 : n < 4 * (m + 1)) :
    n = 1 * (m + 1) ∨ n = 2 * (m + 1) ∨ n = 3 * (m + 1) := by
  match h with
  | ⟨0, e⟩ => rw [e, Nat.zero_mul] at h0; exact absurd h0 (Nat.lt_irrefl 0)
  | ⟨1, e⟩ => exact Or.inl e
  | ⟨2, e⟩ => exact Or.inr (Or.inl e)
  | ⟨3, e⟩ => exact Or.inr (Or.inr e)
  | ⟨c + 4, e⟩ =>
    exfalso
    have : 4 * (m + 1) ≤ n := by
      rw [e, show (c + 4) * (m + 1) = c * (m + 1) + 4 * (m + 1) by lib_nat]
      exact Nat.le_add_left _ _
    exact Nat.lt_irrefl n (Nat.lt_of_lt_of_le h4 this)

theorem odd_of_prime (hpr : ∀ d, Dv d (m + 1) → d = 1 ∨ d = m + 1) (hm : 2 ≤ m) (x : Nat)
    (h : m + 1 = 2 * x) : False := by
  cases hpr 2 ⟨x, by rw [h]; lib_nat⟩ with
  | inl e => exact Nat.noConfusion (Nat.succ.inj e)
  | inr e =>
    have : m = 1 := Nat.succ.inj e.symm
    rw [this] at hm
    exact Nat.not_succ_le_self 1 hm

theorem par_sq (u : Nat) : par (u * u) = par u := by
  rw [par_mul]; cases par u <;> rfl

theorem case2_absurd (hpr : ∀ d, Dv d (m + 1) → d = 1 ∨ d = m + 1) (hm : 2 ≤ m) (u v : Nat)
    (h : u * u + 3 * (v * v) = 2 * (m + 1)) : False := by
  have hp : par (u * u + 3 * (v * v)) = false := by
    rw [h, par_mul]; rfl
  rw [par_add, par_sq, par_mul 3, par_sq] at hp
  have heq : par u = par v := by
    revert hp
    show bx (par u) (true && par v) = false → par u = par v
    cases par u <;> cases par v <;> intro hh <;> first | rfl | exact Bool.noConfusion hh
  cases hu : par u with
  | false =>
    have hv : par v = false := heq ▸ hu
    match (par_split u).1 hu, (par_split v).1 hv with
    | ⟨a, ea⟩, ⟨b, eb⟩ =>
      apply odd_of_prime m hpr hm (a * a + 3 * (b * b))
      apply Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ 1)
      rw [← h, ea, eb]; lib_nat
  | true =>
    have hv : par v = true := heq ▸ hu
    match (par_split u).2 hu, (par_split v).2 hv with
    | ⟨a, ea⟩, ⟨b, eb⟩ =>
      apply odd_of_prime m hpr hm (a * a + a + 3 * (b * b) + 3 * b + 1)
      apply Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ 1)
      rw [← h, ea, eb]; lib_nat

theorem prime3' : ∀ d, d ∣ 3 → d = 1 ∨ d = 3 := fun d hd => Eisen.prime3 d (PrimRoot.dv_of_dvd hd)

theorem case3 (u v : Nat) (h : u * u + 3 * (v * v) = 3 * (m + 1)) : ∃ x y, x * x + 3 * (y * y) = m + 1 := by
  have h3 : Dv (2 + 1) (3 * (v * v) + u * u) := ⟨m + 1, by rw [Nat.add_comm, h]; lib_nat⟩
  have h3v : Dv (2 + 1) (3 * (v * v)) := ⟨v * v, by lib_nat⟩
  have hu : 3 ∣ u * u := PrimRoot.dvd_of_dv (dv_sub 2 _ _ h3v h3)
  have hu' : 3 ∣ u := by
    cases LibGcd.euclid_prime prime3' hu with
    | inl x => exact x
    | inr x => exact x
  match hu' with
  | ⟨w, ew⟩ =>
    refine ⟨v, w, Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ 2) ?_⟩
    rw [← h, ew]; lib_nat

/-- **p ≡ 1 (mod 3) ⇒ p = u² + 3v².** -/
theorem eisen_norm (J : Nat) (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (h3 : 2 ≤ J)
    (hd : Dv (1 + 2) (J + 1)) : ∃ u v, u * u + 3 * (v * v) = J + 1 + 1 := by
  match Eisen.split_neg3 J hpr hd, TwoSquares.isqrt (J + 1) with
  | ⟨z, hz⟩, ⟨k, hk1, hk2⟩ =>
    have hk : k * k < J + 1 + 1 := Nat.lt_succ_of_le hk1
    have hlen : J + 1 + 1 < (TwoSquares.grid (k + 1) (k + 1)).length := by
      rw [TwoSquares.len_grid]
      exact Nat.lt_of_le_of_ne (Nat.succ_le_of_lt hk2) (fun e =>
        TwoSquares.not_square (J + 1) k (Nat.succ_le_succ (Nat.zero_le _)) hpr e.symm)
    match collision (fun x => md (J + 1) (x.1 + z.val * x.2)) (J + 1 + 1)
        (TwoSquares.grid (k + 1) (k + 1)) (TwoSquares.dist_grid (k + 1) (k + 1)) (fun x => md_lt _ _) hlen with
    | ⟨(a, b), (a', b'), hx, hx', hne, hf⟩ =>
      have ma := TwoSquares.mem_grid (k + 1) (a, b) (k + 1) hx
      have ma' := TwoSquares.mem_grid (k + 1) (a', b') (k + 1) hx'
      have hc : (ring (J + 1)).add (mk _ a) ((ring _).mul z (mk _ b))
          = (ring (J + 1)).add (mk _ a') ((ring _).mul z (mk _ b')) := by
        rw [← mk_val _ z, TwoPower.mk_mul, TwoPower.mk_mul, PrimeOneModQ.mk_add, PrimeOneModQ.mk_add]
        exact Subtype.ext hf
      match core3 (J + 1) z hz k a b a' b' hk (Nat.le_of_lt_succ ma.1) (Nat.le_of_lt_succ ma.2)
          (Nat.le_of_lt_succ ma'.1) (Nat.le_of_lt_succ ma'.2) hne hc with
      | ⟨u, v, hdv, h0, h4⟩ =>
        cases mult_cases (J + 1) _ hdv h0 h4 with
        | inl e => exact ⟨u, v, e.trans (Nat.one_mul _)⟩
        | inr e =>
          cases e with
          | inl e2 => exact absurd (case2_absurd (J + 1) hpr (Nat.le_succ_of_le h3) u v e2) (fun x => x)
          | inr e3 => exact case3 (J + 1) u v e3

end EisenNorm

#print axioms EisenNorm.sq3_zero
#print axioms EisenNorm.three_mk
#print axioms EisenNorm.core3
#print axioms EisenNorm.mult_cases
#print axioms EisenNorm.odd_of_prime
#print axioms EisenNorm.par_sq
#print axioms EisenNorm.case2_absurd
#print axioms EisenNorm.prime3'
#print axioms EisenNorm.case3
#print axioms EisenNorm.eisen_norm
