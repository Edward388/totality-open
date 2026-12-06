/-
  lang/ThetaCoef — T43, cycle 196: the coefficients of the theta series θ_ψ at p^k (ψ the Hecke character of ℚ(i)).

  π = a + bi primary of norm p. The primary elements of norm p^k are exactly π^j π̄^(k−j), j = 0..k:
    primary_list     π^j π̄^l is primary of norm p^(j+l)
    primary_only     every primary α with N(α) = p^k is some π^j π̄^l, j + l = k        (GaussFactor + GaussCube.unit_primary)
    T, T_rec, cT_init  c_k = Re T_k = Σ_{j=0..k} Re(π^j π̄^(k−j)) satisfies c_0 = 1, c_1 = 2a, c_{k+2} = 2a c_{k+1} − p c_k
  so the p-part of L(θ_ψ, s) is 1/(1 − a_p p^(−s) + p^(1−2s)), the L-factor of E: y² = x³ − x (ZetaAll).

  Lean 4 core only, proofs by hand (lib_int, lib_nat), no axioms.
-/
import W1.lang.GaussPow
import W1.lang.ZetaAll

namespace ThetaCoef

open FTAChain LibInt GaussInt GaussFactor GaussCube GaussPow

theorem gnorm_pow (x : GI) : ∀ n, gnorm (gpow x n) = ipow (gnorm x) n
  | 0 => by show (1 : Int) * 1 + 0 * 0 = 1; rfl
  | n + 1 => by
    show gnorm (gmul (gpow x n) x) = ipow (gnorm x) n * gnorm x
    rw [norm_mul, gnorm_pow x n]

theorem primary_list (a b : Int) (hπ : Primary ⟨a, b⟩) (j l : Nat) :
    Primary (gmul (gpow ⟨a, b⟩ j) (gpow ⟨a, -b⟩ l)) ∧
      gnorm (gmul (gpow ⟨a, b⟩ j) (gpow ⟨a, -b⟩ l)) = ipow (a * a + b * b) (j + l) := by
  refine ⟨prim_mul _ _ (prim_pow _ hπ j) (prim_pow _ (prim_conj ⟨a, b⟩ hπ) l), ?_⟩
  rw [norm_mul, gnorm_pow, gnorm_pow, FinPow2.ipow_add]
  show ipow (a * a + b * b) j * ipow (a * a + -b * -b) l = _
  rw [show a * a + -b * -b = a * a + b * b by lib_int]

theorem primary_only (p : Nat) (hp : ∀ d, Dv d (p + 1 + 1) → d = 1 ∨ d = p + 1 + 1) (a b : Int)
    (hab : a * a + b * b = Int.ofNat (p + 1 + 1)) (hπ : Primary ⟨a, b⟩) (k : Nat) (x : GI) (hx : Primary x)
    (hN : gnorm x = ipow (Int.ofNat (p + 1 + 1)) k) :
    ∃ j l, j + l = k ∧ x = gmul (gpow ⟨a, b⟩ j) (gpow ⟨a, -b⟩ l) := by
  match factor p hp a b hab k x hN with
  | ⟨u, j, l, hu, hjl, hx'⟩ =>
    have hc := (primary_list a b hπ j l).1
    have h1 := unit_primary u _ hu hc (by rw [← hx']; exact hx)
    exact ⟨j, l, hjl, by rw [hx', h1, gone_mul]⟩

/-- c_k = Σ_{j=0..k} Re(π^j π̄^(k−j)), via the ℤ[i]-valued sum T_k. -/
def T (a b : Int) : Nat → GI
  | 0 => gone
  | k + 1 => gmul ⟨a, b⟩ (T a b k) |> fun t => ⟨t.re + (gpow ⟨a, -b⟩ (k + 1)).re, t.im + (gpow ⟨a, -b⟩ (k + 1)).im⟩

theorem T_rec (a b : Int) (k : Nat) :
    (T a b (k + 2)).re = 2 * a * (T a b (k + 1)).re - (a * a + b * b) * (T a b k).re := by
  show (gmul ⟨a, b⟩ (T a b (k + 1))).re + (gmul (gpow ⟨a, -b⟩ (k + 1)) ⟨a, -b⟩).re = 2 * a * (T a b (k + 1)).re - (a * a + b * b) * (T a b k).re
  show a * (T a b (k + 1)).re - b * (T a b (k + 1)).im + ((gpow ⟨a, -b⟩ (k + 1)).re * a - (gpow ⟨a, -b⟩ (k + 1)).im * -b) = _
  show a * ((gmul ⟨a, b⟩ (T a b k)).re + (gpow ⟨a, -b⟩ (k + 1)).re) - b * ((gmul ⟨a, b⟩ (T a b k)).im + (gpow ⟨a, -b⟩ (k + 1)).im)
    + ((gpow ⟨a, -b⟩ (k + 1)).re * a - (gpow ⟨a, -b⟩ (k + 1)).im * -b)
    = 2 * a * ((gmul ⟨a, b⟩ (T a b k)).re + (gpow ⟨a, -b⟩ (k + 1)).re) - (a * a + b * b) * (T a b k).re
  show a * ((a * (T a b k).re - b * (T a b k).im) + (gpow ⟨a, -b⟩ (k + 1)).re) - b * ((a * (T a b k).im + b * (T a b k).re) + (gpow ⟨a, -b⟩ (k + 1)).im)
    + ((gpow ⟨a, -b⟩ (k + 1)).re * a - (gpow ⟨a, -b⟩ (k + 1)).im * -b)
    = 2 * a * ((a * (T a b k).re - b * (T a b k).im) + (gpow ⟨a, -b⟩ (k + 1)).re) - (a * a + b * b) * (T a b k).re
  lib_int

/-- the coefficients c_k = Re T_k: c_0 = 1, c_1 = 2a, c_{k+2} = 2a c_{k+1} − p c_k (the L-factor 1/(1 − a_p X + p X²)). -/
theorem cT_init (a b : Int) : (T a b 0).re = 1 ∧ (T a b 1).re = 2 * a := by
  refine ⟨rfl, ?_⟩
  show a * 1 - b * 0 + (1 * a - 0 * -b) = 2 * a
  lib_int

end ThetaCoef

#print axioms ThetaCoef.gnorm_pow
#print axioms ThetaCoef.primary_list
#print axioms ThetaCoef.primary_only
#print axioms ThetaCoef.T
#print axioms ThetaCoef.T_rec
#print axioms ThetaCoef.cT_init
