/-
  lang/GaussPow — T43, cycle 171: primary elements of norm p^N prime to p are π^N and π̄^N.

  π = a + bi primary, a² + b² = p prime. If α is primary, N(α) = p^N and p ∤ Re α, then Re α = Re π^N:
    gconj_mul, conj_pow     conjugation is multiplicative; π̄^n = conj(π^n)
    mixed                   π^(j+1) π̄^(l+1) = p · π^j π̄^l
    pow_primary             GaussFactor: α = u π^j π̄^l; j, l ≥ 1 give p | Re α; else u = 1 and Re α = Re π^N.

  Lean 4 core only, proofs by hand (lib_int, lib_nat), no axioms.
-/
import W1.lang.GaussCube

namespace GaussPow

open FTAChain LibInt FermatUnique GaussInt GaussFactor GaussCube

theorem gconj_mul (x y : GI) : gconj (gmul x y) = gmul (gconj x) (gconj y) :=
  gi_ext _ _ (by show x.re * y.re - x.im * y.im = x.re * y.re - -x.im * -y.im; lib_int)
    (by show -(x.re * y.im + x.im * y.re) = x.re * -y.im + -x.im * y.re; lib_int)

theorem conj_pow (a b : Int) : ∀ n, gpow ⟨a, -b⟩ n = gconj (gpow ⟨a, b⟩ n)
  | 0 => gi_ext _ _ rfl (by show (0 : Int) = -0; rfl)
  | n + 1 => by
    show gmul (gpow ⟨a, -b⟩ n) ⟨a, -b⟩ = gconj (gmul (gpow ⟨a, b⟩ n) ⟨a, b⟩)
    rw [gconj_mul, conj_pow a b n]; rfl

def real (P : Int) : GI := ⟨P, 0⟩

theorem real_re (P : Int) (z : GI) : (gmul (real P) z).re = P * z.re := by
  show P * z.re - 0 * z.im = P * z.re; lib_int

theorem real_comm_u (P : Int) (u z : GI) : gmul u (gmul (real P) z) = gmul (real P) (gmul u z) := by
  rw [← gmul_assoc, gmul_comm u, gmul_assoc]

theorem mixed (a b : Int) (j l : Nat) :
    gmul (gpow ⟨a, b⟩ (j + 1)) (gpow ⟨a, -b⟩ (l + 1)) = gmul (real (a * a + b * b)) (gmul (gpow ⟨a, b⟩ j) (gpow ⟨a, -b⟩ l)) := by
  have hpp : gmul ⟨a, b⟩ ⟨a, -b⟩ = real (a * a + b * b) :=
    gi_ext _ _ (by show a * a - b * -b = a * a + b * b; lib_int) (by show a * -b + b * a = 0; lib_int)
  show gmul (gmul (gpow ⟨a, b⟩ j) ⟨a, b⟩) (gmul (gpow ⟨a, -b⟩ l) ⟨a, -b⟩) = _
  rw [gmul_assoc, ← gmul_assoc ⟨a, b⟩, gmul_comm ⟨a, b⟩ (gpow ⟨a, -b⟩ l), gmul_assoc, hpp,
    ← gmul_assoc, gmul_comm _ (real _)]

/-- **Primary α of norm p^N with p ∤ Re α has Re α = Re π^N.** -/
theorem pow_primary (p : Nat) (hp : ∀ d, Dv d (p + 1 + 1) → d = 1 ∨ d = p + 1 + 1) (a b : Int)
    (hab : a * a + b * b = Int.ofNat (p + 1 + 1)) (hπ : Primary ⟨a, b⟩) (N : Nat) (x : GI) (hx : Primary x)
    (hN : gnorm x = ipow (Int.ofNat (p + 1 + 1)) N) (hA : ¬ ∃ w, x.re = Int.ofNat (p + 1 + 1) * w) :
    x.re = (gpow ⟨a, b⟩ N).re := by
  match factor p hp a b hab N x hN with
  | ⟨u, j, l, hu, hjl, hx'⟩ =>
    match j, l with
    | j + 1, l + 1 =>
      exfalso; apply hA
      refine ⟨(gmul u (gmul (gpow ⟨a, b⟩ j) (gpow ⟨a, -b⟩ l))).re, ?_⟩
      rw [hx', mixed, real_comm_u, real_re, hab]
    | 0, l =>
      have hl : l = N := (Nat.zero_add l).symm.trans hjl
      subst hl
      have hc : Primary (gmul (gpow ⟨a, b⟩ 0) (gpow ⟨a, -b⟩ l)) :=
        prim_mul _ _ prim_one (prim_pow _ (prim_conj ⟨a, b⟩ hπ) l)
      have h1 := unit_primary u _ hu hc (by rw [← hx']; exact hx)
      rw [hx', h1, gone_mul, show gpow ⟨a, b⟩ 0 = gone from rfl, gone_mul, conj_pow]
      rfl
    | j + 1, 0 =>
      have hl : j + 1 = N := hjl
      subst hl
      have hc : Primary (gmul (gpow ⟨a, b⟩ (j + 1)) (gpow ⟨a, -b⟩ 0)) := prim_mul _ _ (prim_pow _ hπ _) prim_one
      have h1 := unit_primary u _ hu hc (by rw [← hx']; exact hx)
      rw [hx', h1, gone_mul, show gpow ⟨a, -b⟩ 0 = gone from rfl, gmul_comm, gone_mul]

end GaussPow

#print axioms GaussPow.gconj_mul
#print axioms GaussPow.conj_pow
#print axioms GaussPow.real
#print axioms GaussPow.real_re
#print axioms GaussPow.real_comm_u
#print axioms GaussPow.mixed
#print axioms GaussPow.pow_primary
