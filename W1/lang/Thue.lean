/-
  lang/Thue — T43, cycle 25: Thue's collision gives p = u² + v² (the algebraic core of Fermat's two squares theorem).

  p = m + 1, y ∈ ℤ/p with y² = −1 (p ≡ 1 mod 4, lang/GaussSplit). If two different grid points (a, b), (a', b') with
  coordinates ≤ k, k² < p, satisfy a + y b ≡ a' + y b' (mod p), then with u = |a − a'|, v = |b − b'|:
    shift_eq           A + yB = A' + yB'  ⇒  A − A' = y (B' − B)        (any commutative ring)
    sq_sum_zero        X = yY, y² = −1  ⇒  X² + Y² = 0
    diff_sq            (mk a − mk a')² = (mk u)²  for a = a' + u or a' = a + u
    between            p | n, 0 < n < 2p  ⇒  n = p
    thue_core          u² + v² = p
  Next (cycle 26): the grid and the pigeonhole collision (lang/Pigeon) supply the two points, giving p = u² + v² for
  every prime p ≡ 1 (mod 4) — the norm form of the split primes of ℤ[i].

  Lean 4 core only, proofs by hand, no axioms.
-/
import W1.lang.TwoPower
import W1.lang.PrimeOneModQ

namespace Thue

open FTAChain ZMod

section ring
variable {R : Type} (K : DetChain.CRing R)

theorem shift_eq (A A' B B' y : R) (h : K.add A (K.mul y B) = K.add A' (K.mul y B')) :
    K.add A (K.neg A') = K.mul y (K.add B' (K.neg B)) := by
  have e := congrArg (fun z => K.add z (K.add (K.neg A') (K.neg (K.mul y B)))) h
  have l : K.add (K.add A (K.mul y B)) (K.add (K.neg A') (K.neg (K.mul y B))) = K.add A (K.neg A') := by
    rw [DetChain.add_mid4, K.add_neg (K.mul y B), DetChain.add_zero']
  have r : K.add (K.add A' (K.mul y B')) (K.add (K.neg A') (K.neg (K.mul y B))) = K.mul y (K.add B' (K.neg B)) := by
    rw [DetChain.add_mid4, K.add_neg A', K.zero_add, K.distrib, YMChain.mul_neg_r K]
  exact l.symm.trans (e.trans r)

theorem sq_sum_zero (X Y y : R) (hy : K.mul y y = K.neg K.one) (h : X = K.mul y Y) :
    K.add (K.mul X X) (K.mul Y Y) = K.zero := by
  rw [h, K.mul_assoc, ← K.mul_assoc Y y Y, K.mul_comm Y y, K.mul_assoc y Y Y, ← K.mul_assoc, hy,
    DetChain.neg_mul_left, K.one_mul, DetChain.add_neg']

theorem add_neg_add (x z : R) : K.add x (K.neg (K.add x z)) = K.neg z := by
  apply DetChain.neg_unique
  rw [K.add_assoc, K.add_comm (K.neg (K.add x z)) z, ← K.add_assoc, K.add_neg]

theorem negsq (x : R) : K.mul (K.neg x) (K.neg x) = K.mul x x := by
  rw [DetChain.neg_mul_left, YMChain.mul_neg_r K, DetChain.neg_neg']

end ring

variable (m : Nat)

theorem diff_sq (a a' u : Nat) (h : a = a' + u ∨ a' = a + u) :
    (ring m).mul ((ring m).add (mk m a) ((ring m).neg (mk m a'))) ((ring m).add (mk m a) ((ring m).neg (mk m a')))
      = (ring m).mul (mk m u) (mk m u) := by
  cases h with
  | inl e =>
    rw [e, ← PrimeOneModQ.mk_add, (ring m).add_comm (mk m a') (mk m u), (ring m).add_assoc, (ring m).add_neg,
      DetChain.add_zero']
  | inr e =>
    rw [e, ← PrimeOneModQ.mk_add, add_neg_add, negsq]

theorem dist_exists (a a' : Nat) : ∃ u, a = a' + u ∨ a' = a + u := by
  cases Nat.le_total a' a with
  | inl h => match Nat.le.dest h with | ⟨u, e⟩ => exact ⟨u, Or.inl e.symm⟩
  | inr h => match Nat.le.dest h with | ⟨u, e⟩ => exact ⟨u, Or.inr e.symm⟩

theorem dist_le (a a' u k : Nat) (ha : a ≤ k) (ha' : a' ≤ k) (h : a = a' + u ∨ a' = a + u) : u ≤ k := by
  cases h with
  | inl e => exact Nat.le_trans (by rw [e]; exact Nat.le_add_left u a') ha
  | inr e => exact Nat.le_trans (by rw [e]; exact Nat.le_add_left u a) ha'

theorem between (p n : Nat) (h : Dv p n) (h0 : 0 < n) (h2 : n < p + p) : n = p := by
  match h with
  | ⟨0, e⟩ => rw [e, Nat.zero_mul] at h0; exact absurd h0 (Nat.lt_irrefl 0)
  | ⟨1, e⟩ => rw [e, Nat.one_mul]
  | ⟨c + 2, e⟩ =>
    exfalso
    have : p + p ≤ n := by
      rw [e, Nat.succ_mul, Nat.succ_mul]
      exact Nat.add_le_add_right (Nat.le_add_left p (c * p)) p
    exact Nat.lt_irrefl n (Nat.lt_of_lt_of_le h2 this)

theorem zero_of_sq (u : Nat) (h : u * u = 0) : u = 0 := by
  cases u with
  | zero => rfl
  | succ u' => exact Nat.noConfusion (show Nat.succ ((u' + 1) * u' + u') = 0 from h)

/-- **Thue core.** -/
theorem thue_core (y : Zp m) (hy : (ring m).mul y y = (ring m).neg (ring m).one) (k a b a' b' : Nat)
    (hk : k * k < m + 1) (ha : a ≤ k) (hb : b ≤ k) (ha' : a' ≤ k) (hb' : b' ≤ k) (hne : (a, b) ≠ (a', b'))
    (hc : (ring m).add (mk m a) ((ring m).mul y (mk m b)) = (ring m).add (mk m a') ((ring m).mul y (mk m b'))) :
    ∃ u v, u * u + v * v = m + 1 := by
  match dist_exists a a', dist_exists b' b with
  | ⟨u, hu⟩, ⟨v, hv⟩ =>
    refine ⟨u, v, ?_⟩
    have hX := shift_eq (ring m) _ _ _ _ y hc
    have hs := sq_sum_zero (ring m) _ _ y hy hX
    rw [diff_sq m a a' u hu, diff_sq m b' b v hv, TwoPower.mk_mul, TwoPower.mk_mul, PrimeOneModQ.mk_add] at hs
    have hd : Dv (m + 1) (u * u + v * v) := md_zero_dv m _ (congrArg Subtype.val hs)
    have uk : u ≤ k := dist_le a a' u k ha ha' hu
    have vk : v ≤ k := dist_le b' b v k hb' hb hv
    apply between (m + 1) _ hd
    · cases Nat.eq_zero_or_pos (u * u + v * v) with
      | inr h => exact h
      | inl h =>
        exfalso
        have hu0 : u * u = 0 := Nat.eq_zero_of_le_zero (h ▸ Nat.le_add_right (u * u) (v * v))
        have hv0 : v * v = 0 := Nat.eq_zero_of_le_zero (h ▸ Nat.le_add_left (v * v) (u * u))
        have u0 := zero_of_sq u hu0
        have v0 := zero_of_sq v hv0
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
    · exact Nat.add_lt_add (Nat.lt_of_le_of_lt (Nat.mul_le_mul uk uk) hk) (Nat.lt_of_le_of_lt (Nat.mul_le_mul vk vk) hk)

end Thue

#print axioms Thue.shift_eq
#print axioms Thue.sq_sum_zero
#print axioms Thue.add_neg_add
#print axioms Thue.negsq
#print axioms Thue.diff_sq
#print axioms Thue.dist_exists
#print axioms Thue.dist_le
#print axioms Thue.between
#print axioms Thue.zero_of_sq
#print axioms Thue.thue_core
