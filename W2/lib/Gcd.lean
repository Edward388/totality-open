/-
  lib/Gcd.lean — T46 shared library, cycle 7: greatest common divisor, Bézout, Gauss's lemma (agent1 request #4).

  Divisibility is core `m ∣ n` (∃ c, n = m * c) as it is. Core Nat.gcd / Nat.dvd_* lemmas use propext, so they are not used.
    bezout        ∀ m n, ∃ g, g ∣ m ∧ g ∣ n ∧ (∀ d, d ∣ m → d ∣ n → d ∣ g) ∧ ∃ a b : Int, a·m + b·n = g
                  (subtractive Euclid, induction on m + n; integer coefficients, computations by lib_int)
    coprime_bezout  (∀ d, d∣m → d∣n → d = 1) → ∃ a b : Int, a·m + b·n = 1
    gauss         (∀ d, d∣m → d∣n → d = 1) → m ∣ r * n → m ∣ r
    coprime_mul_dvd  coprime m, n,  m ∣ r,  n ∣ r  ⇒  m * n ∣ r
    euclid_prime  a prime (divisors only 1 and p) p ∣ a * b → p ∣ a ∨ p ∣ b
  Integer bridge: IDv (integer divisibility), idv_nat (ofNat m ∣ ofNat r ⇒ m ∣ r).

  Lean 4 core, hand proofs, no axioms.
-/
import W2.lib.IntRing

namespace LibGcd
open LibInt

/-! ## Basic divisibility of natural numbers -/

theorem dvd_refl' (m : Nat) : m ∣ m := ⟨1, (FTAChain.nmul_one m).symm⟩
theorem dvd_zero' (m : Nat) : m ∣ 0 := ⟨0, rfl⟩
theorem one_dvd' (m : Nat) : 1 ∣ m := ⟨m, by lib_nat⟩

theorem dvd_add' {g m n : Nat} (h1 : g ∣ m) (h2 : g ∣ n) : g ∣ m + n := by
  obtain ⟨c, hc⟩ := h1
  obtain ⟨e, he⟩ := h2
  exact ⟨c + e, by rw [hc, he]; lib_nat⟩

theorem dvd_mul_right' {g m : Nat} (h : g ∣ m) (k : Nat) : g ∣ m * k := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c * k, by rw [hc]; lib_nat⟩

theorem dvd_trans' {a b c : Nat} (h1 : a ∣ b) (h2 : b ∣ c) : a ∣ c := by
  obtain ⟨x, hx⟩ := h1
  obtain ⟨y, hy⟩ := h2
  exact ⟨x * y, by rw [hy, hx]; lib_nat⟩

/-! ## Integer divisibility and the bridge -/

def IDv (x y : Int) : Prop := ∃ c, y = x * c

theorem idv_of_nat {m n : Nat} (h : m ∣ n) : IDv (Int.ofNat m) (Int.ofNat n) := by
  obtain ⟨c, hc⟩ := h
  exact ⟨Int.ofNat c, by rw [hc]; rfl⟩

theorem idv_lin {d x y : Int} (h1 : IDv d x) (h2 : IDv d y) (a b : Int) : IDv d (a * x + b * y) := by
  obtain ⟨c, hc⟩ := h1
  obtain ⟨e, he⟩ := h2
  exact ⟨a * c + b * e, by rw [hc, he]; lib_int⟩

/-- From integer to natural divisibility: ofNat m ∣ ofNat r ⇒ m ∣ r. -/
theorem idv_nat {m r : Nat} (h : IDv (Int.ofNat m) (Int.ofNat r)) : m ∣ r := by
  obtain ⟨k, hk⟩ := h
  cases k with
  | ofNat t => exact ⟨t, Int.ofNat.inj hk⟩
  | negSucc t =>
    have h' : Int.ofNat r = Int.negOfNat (m * (t + 1)) := hk
    cases hm : m * (t + 1) with
    | zero =>
      rw [hm] at h'
      have r0 : r = 0 := Int.ofNat.inj h'
      rw [r0]; exact dvd_zero' m
    | succ u => rw [hm] at h'; exact Int.noConfusion h'

/-! ## Bézout -/

theorem le_add' (a : Nat) : ∀ b, a ≤ a + b
  | 0 => Nat.le.refl
  | b + 1 => Nat.le.step (le_add' a b)

theorem le_dest {a b : Nat} (h : a ≤ b) : ∃ d, b = a + d := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih => obtain ⟨d, hd⟩ := ih; exact ⟨d + 1, by rw [hd]; rfl⟩

def Bez (m n : Nat) : Prop :=
  ∃ g, g ∣ m ∧ g ∣ n ∧ (∀ d, d ∣ m → d ∣ n → d ∣ g) ∧ ∃ a b : Int, a * Int.ofNat m + b * Int.ofNat n = Int.ofNat g

theorem bez_swap {m n : Nat} (h : Bez m n) : Bez n m := by
  obtain ⟨g, h1, h2, h3, a, b, hab⟩ := h
  exact ⟨g, h2, h1, fun d d1 d2 => h3 d d2 d1, b, a, by rw [← hab]; lib_int⟩

/-- One step: Bez m d ⇒ Bez m (m + d). -/
theorem bez_step {m d : Nat} (h : Bez m d) : Bez m (m + d) := by
  obtain ⟨g, h1, h2, h3, a, b, hab⟩ := h
  refine ⟨g, h1, dvd_add' h1 h2, ?_, a - b, b, ?_⟩
  · intro e e1 e2
    apply h3 e e1
    apply idv_nat
    have := idv_lin (idv_of_nat e2) (idv_of_nat e1) 1 (-1)
    have eq : (1 : Int) * Int.ofNat (m + d) + -1 * Int.ofNat m = Int.ofNat d := by
      show (1 : Int) * (Int.ofNat m + Int.ofNat d) + -1 * Int.ofNat m = Int.ofNat d
      lib_int
    rw [eq] at this; exact this
  · rw [← hab]
    show (a - b) * Int.ofNat m + b * (Int.ofNat m + Int.ofNat d) = a * Int.ofNat m + b * Int.ofNat d
    lib_int

theorem bez_fuel : ∀ s m n : Nat, m + n ≤ s → Bez m n
  | _, 0, n, _ => ⟨n, dvd_zero' n, dvd_refl' n, fun _ _ h => h, 0, 1, by lib_int⟩
  | _, m + 1, 0, _ => ⟨m + 1, dvd_refl' _, dvd_zero' _, fun _ h _ => h, 1, 0, by lib_int⟩
  | 0, m + 1, n + 1, hs => by
    rw [show m + 1 + (n + 1) = (m + n + 1) + 1 by lib_nat] at hs
    exact absurd hs (Nat.not_succ_le_zero _)
  | s + 1, m + 1, n + 1, hs => by
    cases Nat.le_total (m + 1) (n + 1) with
    | inl hle =>
      obtain ⟨d, hd⟩ := le_dest hle
      have hf : m + 1 + d ≤ s := by
        apply Nat.le_of_succ_le_succ
        refine Nat.le_trans ?_ hs
        rw [hd, show m + 1 + (m + 1 + d) = (m + 1 + d + 1) + m by lib_nat]
        exact le_add' _ m
      have := bez_step (bez_fuel s (m + 1) d hf)
      rw [← hd] at this; exact this
    | inr hle =>
      obtain ⟨d, hd⟩ := le_dest hle
      have hf : n + 1 + d ≤ s := by
        apply Nat.le_of_succ_le_succ
        refine Nat.le_trans ?_ hs
        rw [hd, show n + 1 + d + (n + 1) = (n + 1 + d + 1) + n by lib_nat]
        exact le_add' _ n
      have := bez_swap (bez_step (bez_fuel s (n + 1) d hf))
      rw [← hd] at this; exact this

/-- **Bézout.** g = gcd(m, n): a common divisor, every common divisor divides g, and g = a·m + b·n (integer coefficients). -/
theorem bezout (m n : Nat) : Bez m n := bez_fuel (m + n) m n Nat.le.refl

/-- Coprime ⇒ a·m + b·n = 1. -/
theorem coprime_bezout {m n : Nat} (hc : ∀ d, d ∣ m → d ∣ n → d = 1) :
    ∃ a b : Int, a * Int.ofNat m + b * Int.ofNat n = 1 := by
  obtain ⟨g, h1, h2, _, a, b, hab⟩ := bezout m n
  rw [hc g h1 h2] at hab
  exact ⟨a, b, hab⟩

/-- **Gauss's lemma.** -/
theorem gauss {m n r : Nat} (hc : ∀ d, d ∣ m → d ∣ n → d = 1) (h : m ∣ r * n) : m ∣ r := by
  obtain ⟨a, b, hab⟩ := coprime_bezout hc
  obtain ⟨c, hcm⟩ := h
  apply idv_nat
  refine ⟨a * Int.ofNat r + b * Int.ofNat c, ?_⟩
  have hrn : Int.ofNat r * Int.ofNat n = Int.ofNat m * Int.ofNat c := by
    show Int.ofNat (r * n) = Int.ofNat (m * c); rw [hcm]
  calc Int.ofNat r = Int.ofNat r * (a * Int.ofNat m + b * Int.ofNat n) := by rw [hab]; lib_int
    _ = Int.ofNat m * (a * Int.ofNat r) + b * (Int.ofNat r * Int.ofNat n) := by lib_int
    _ = Int.ofNat m * (a * Int.ofNat r + b * Int.ofNat c) := by rw [hrn]; lib_int

/-- If coprime m, n both divide r, so does m n. -/
theorem coprime_mul_dvd {m n r : Nat} (hc : ∀ d, d ∣ m → d ∣ n → d = 1) (hm : m ∣ r) (hn : n ∣ r) : m * n ∣ r := by
  obtain ⟨c, hc'⟩ := hm
  have h2 : n ∣ c * m := by rw [show c * m = m * c by lib_nat, ← hc']; exact hn
  obtain ⟨e, he⟩ := gauss (fun d d1 d2 => hc d d2 d1) h2
  exact ⟨e, by rw [hc', he]; lib_nat⟩

theorem dvd_one' {d : Nat} (h : d ∣ 1) : d = 1 := by
  obtain ⟨c, hc⟩ := h
  cases d with
  | zero => rw [FTAChain.nzero_mul] at hc; exact Nat.noConfusion hc
  | succ d => cases c with
    | zero => exact Nat.noConfusion hc
    | succ c =>
      cases d with
      | zero => rfl
      | succ d =>
        rw [show (d + 1 + 1) * (c + 1) = (d * c + d + c + c + 1) + 1 by lib_nat] at hc
        exact Nat.noConfusion (Nat.succ.inj hc)

/-- **Euclid.** If p, whose only divisors are 1 and p, divides a b, it divides a or b. -/
theorem euclid_prime {p a b : Nat} (hp : ∀ d, d ∣ p → d = 1 ∨ d = p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  obtain ⟨g, h1, h2, h3, _⟩ := bezout p b
  cases hp g h1 with
  | inl g1 =>
    refine Or.inl (gauss (n := b) (fun d d1 d2 => dvd_one' ?_) h)
    have := h3 d d1 d2
    rw [g1] at this; exact this
  | inr gp => rw [← gp]; exact Or.inr h2

/-- Test: if the coprime 4 and 9 both divide r, then 36 ∣ r. -/
example (r : Nat) (h4 : 4 ∣ r) (h9 : 9 ∣ r) (hc : ∀ d, d ∣ 4 → d ∣ 9 → d = 1) : 36 ∣ r := coprime_mul_dvd hc h4 h9

end LibGcd

#print axioms LibGcd.bezout
#print axioms LibGcd.coprime_bezout
#print axioms LibGcd.gauss
#print axioms LibGcd.coprime_mul_dvd
#print axioms LibGcd.euclid_prime
#print axioms LibGcd.idv_nat
