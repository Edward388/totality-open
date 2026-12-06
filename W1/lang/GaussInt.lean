/-
  lang/GaussInt — T43, cycle 49: Gaussian integers and the Hecke character of ℚ(i) on primary elements.

  α = a + b i ∈ ℤ[i] as a pair of integers; α is primary when b ≡ 0 (mod 2) and a + b ≡ 1 (mod 4) (α ≡ 1 mod (2 + 2i)).
    gmul, gnorm, gconj
    norm_mul        N(αβ) = N(α) N(β)
    prim_mul        primary · primary is primary            (the Hecke character ψ(α) = α on primary α is multiplicative)
    prim_conj       ᾱ is primary when α is
    prim_choice     u odd, v even ⇒ exactly one of u + vi, −u + vi is primary
    hecke_trace     for primary π = a + bi: ψ(π) + ψ(π̄) = 2a
  With CMModular (a_p(y² = x³ − x) = ±2u) and TwoSquares (p = u² + v²): |a_p| = |ψ(π) + ψ(π̄)| at every split prime, π the
  primary prime above p; the sign is the remaining statement (a_p = ψ(π) + ψ(π̄) exactly, a mod-8 count on the curve).

  Lean 4 core only, proofs by hand (lib_int from lib_shared), no axioms.
-/
import W1.lib.IntRing
import W1.lib.Gcd
import W1.QRChain

namespace GaussInt

open LibGcd QRChain

structure GI where
  re : Int
  im : Int

def gmul (x y : GI) : GI := ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩
def gconj (x : GI) : GI := ⟨x.re, -x.im⟩
def gnorm (x : GI) : Int := x.re * x.re + x.im * x.im

def Primary (x : GI) : Prop := IDv 2 x.im ∧ IDv 4 (x.re + x.im - 1)

theorem int_even_odd (z : Int) : (∃ e, z = 2 * e) ∨ (∃ e, z = 2 * e + 1) := by
  cases z with
  | ofNat n =>
    cases hp : par n with
    | false => match (par_split n).1 hp with
      | ⟨k, hk⟩ => exact Or.inl ⟨Int.ofNat k, by
          rw [hk]; show Int.ofNat k + Int.ofNat k = 2 * Int.ofNat k; lib_int⟩
    | true => match (par_split n).2 hp with
      | ⟨k, hk⟩ => exact Or.inr ⟨Int.ofNat k, by
          rw [hk]; show Int.ofNat k + Int.ofNat k + 1 = 2 * Int.ofNat k + 1; lib_int⟩
  | negSucc n =>
    have e : Int.negSucc n = -Int.ofNat (n + 1) := rfl
    rw [e]
    cases hp : par (n + 1) with
    | false => match (par_split (n + 1)).1 hp with
      | ⟨k, hk⟩ => exact Or.inl ⟨-Int.ofNat k, by
          rw [hk]; show -(Int.ofNat k + Int.ofNat k) = 2 * -Int.ofNat k; lib_int⟩
    | true => match (par_split (n + 1)).2 hp with
      | ⟨k, hk⟩ => exact Or.inr ⟨-Int.ofNat k - 1, by
          rw [hk]; show -(Int.ofNat k + Int.ofNat k + 1) = 2 * (-Int.ofNat k - 1) + 1; lib_int⟩

theorem two_ne_one (e : Int) (h : 2 * e = 1) : False := by
  cases e with
  | ofNat n =>
    have h' : Int.ofNat (2 * n) = Int.ofNat 1 := h
    have := congrArg par (Int.ofNat.inj h')
    rw [show 2 * n = n + n by lib_nat, par_double] at this
    exact Bool.noConfusion this
  | negSucc n =>
    have h' : Int.negSucc (2 * n + 1) = Int.ofNat 1 := by
      have : (2 : Int) * Int.negSucc n = Int.negSucc (2 * n + 1) := by
        show -(2 * Int.ofNat (n + 1)) = Int.negSucc (2 * n + 1)
        rw [show (2 : Int) * Int.ofNat (n + 1) = Int.ofNat (2 * n + 1 + 1) by
          show Int.ofNat (2 * (n + 1)) = Int.ofNat (2 * n + 1 + 1); rw [show 2 * (n + 1) = 2 * n + 1 + 1 by lib_nat]]
        rfl
      rw [← this]; exact h
    exact Int.noConfusion h'

theorem int_odd_ne_even (w t : Int) (h : 2 * w + 1 = 2 * t) : False :=
  two_ne_one (t - w) (by rw [show 2 * (t - w) = 2 * t - 2 * w by lib_int, ← h]; lib_int)

theorem norm_mul (x y : GI) : gnorm (gmul x y) = gnorm x * gnorm y := by
  show (x.re * y.re - x.im * y.im) * (x.re * y.re - x.im * y.im) + (x.re * y.im + x.im * y.re) * (x.re * y.im + x.im * y.re)
    = (x.re * x.re + x.im * x.im) * (y.re * y.re + y.im * y.im)
  lib_int

theorem prim_mul (x y : GI) (hx : Primary x) (hy : Primary y) : Primary (gmul x y) := by
  match hx, hy with
  | ⟨⟨b, hb⟩, ⟨s, hs⟩⟩, ⟨⟨d, hd⟩, ⟨t, ht⟩⟩ =>
    refine ⟨⟨x.re * d + b * y.re, ?_⟩, ⟨s + t + 4 * s * t - 2 * b * d, ?_⟩⟩
    · show x.re * y.im + x.im * y.re = 2 * (x.re * d + b * y.re)
      rw [hb, hd]; lib_int
    · show x.re * y.re - x.im * y.im + (x.re * y.im + x.im * y.re) - 1 = 4 * (s + t + 4 * s * t - 2 * b * d)
      have ex : x.re = 4 * s + 1 - x.im := by rw [← hs]; lib_int
      have ey : y.re = 4 * t + 1 - y.im := by rw [← ht]; lib_int
      rw [ex, ey, hb, hd]; lib_int

theorem prim_conj (x : GI) (hx : Primary x) : Primary (gconj x) := by
  match hx with
  | ⟨⟨b, hb⟩, ⟨s, hs⟩⟩ =>
    refine ⟨⟨-b, ?_⟩, ⟨s - b, ?_⟩⟩
    · show -x.im = 2 * -b
      rw [hb]; lib_int
    · show x.re + -x.im - 1 = 4 * (s - b)
      have ex : x.re = 4 * s + 1 - x.im := by rw [← hs]; lib_int
      rw [ex, hb]; lib_int

/-- **Exactly one sign of the real part is primary** (u odd, v even). -/
theorem prim_choice (u v w c : Int) (hu : u = 2 * w + 1) (hv : v = 2 * c) :
    (Primary ⟨u, v⟩ ∨ Primary ⟨-u, v⟩) ∧ ¬ (Primary ⟨u, v⟩ ∧ Primary ⟨-u, v⟩) := by
  constructor
  · -- u + v − 1 = 2(w + c); if w + c is even the first, else −u + v − 1 = 2(c − w − 1) has the other parity
    match int_even_odd (w + c) with
    | Or.inl ⟨e, he⟩ =>
      left
      exact ⟨⟨c, hv⟩, ⟨e, by show u + v - 1 = 4 * e; rw [hu, hv, show 2 * w + 1 + 2 * c - 1 = 2 * (w + c) by lib_int, he]; lib_int⟩⟩
    | Or.inr ⟨e, he⟩ =>
      right
      exact ⟨⟨c, hv⟩, ⟨c - e - 1, by
        show -u + v - 1 = 4 * (c - e - 1)
        have : w = 2 * e + 1 - c := by rw [← he]; lib_int
        rw [hu, hv, this]; lib_int⟩⟩
  · intro ⟨⟨_, ⟨s, hs⟩⟩, ⟨_, ⟨t, ht⟩⟩⟩
    -- adding: 2v − 2 = 4(s + t) and subtracting: 2u = 4(s − t), so u even
    have h2 : (2 : Int) * u = 4 * (s - t) := by
      have h1 : u + v - 1 = 4 * s := hs
      have h1' : -u + v - 1 = 4 * t := ht
      have : 2 * u = (u + v - 1) - (-u + v - 1) := by lib_int
      rw [this, h1, h1']; lib_int
    have hu2 : u = 2 * (s - t) := by
      have : (2 : Int) * (u - 2 * (s - t)) = 0 := by rw [show (2 : Int) * (u - 2 * (s - t)) = 2 * u - 4 * (s - t) by lib_int, h2]; lib_int
      cases LibInt.int_noZD _ _ this with
      | inl h => exact absurd h (fun e => Nat.noConfusion (Int.ofNat.inj e))
      | inr h =>
        have h0 : u - 2 * (s - t) = 0 := h
        have e1 : u = (u - 2 * (s - t)) + 2 * (s - t) := by lib_int
        rw [h0] at e1
        rw [e1]; lib_int
    rw [hu] at hu2
    exact int_odd_ne_even w (s - t) hu2

/-- **The Hecke trace**: ψ(π) + ψ(π̄) = 2 Re π. -/
theorem hecke_trace (x : GI) : x.re + (gconj x).re = 2 * x.re := by
  show x.re + x.re = 2 * x.re
  lib_int

end GaussInt

#print axioms GaussInt.int_even_odd
#print axioms GaussInt.two_ne_one
#print axioms GaussInt.int_odd_ne_even
#print axioms GaussInt.norm_mul
#print axioms GaussInt.prim_mul
#print axioms GaussInt.prim_conj
#print axioms GaussInt.prim_choice
#print axioms GaussInt.hecke_trace
