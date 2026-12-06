/-
  lang/ZetaAll — T43, cycle 190: the local zeta function of y² = x³ − x at every odd prime p, over every field of order p^N.

    s A P N         s_0 = 2, s_1 = A, s_{N+2} = A s_{N+1} − P s_N   (s_N = α^N + β^N, α + β = A, αβ = P)
    split_seq       2 Re π^N = s(2a, a² + b²) N
    inert_seq       s(0, P) (2M) = 2(−P)^M, s(0, P) (2M + 1) = 0
    zeta_all        for every odd prime p and every F of order p^(N+1) with characteristic p (ker ℤ → F = pℤ):
                    a(F) = s(a_p, p)(N + 1),   a_p = −Σ_{𝔽_p} χ(x³ − x)
  i.e. Z(E/𝔽_p, T) = (1 − a_p T + pT²)/((1 − T)(1 − pT)) on every such field — the GL2 L-factor of the CM form at p.

  Lean 4 core only, proofs by hand (lib_int, lib_nat), no axioms.
-/
import W1.lang.SplitAll
import W1.lang.InertAll
import W1.lang.ZetaRec
import W1.lang.EveryPrime

namespace ZetaAll

open FTAChain ZMod YMChain FiniteRecChain Frobenius GaussInt GaussFactor
open LibRing (castZ castN)

def s (A P : Int) : Nat → Int
  | 0 => 2
  | 1 => A
  | n + 2 => A * s A P (n + 1) - P * s A P n

theorem split_seq (a b : Int) : ∀ N, 2 * (gpow ⟨a, b⟩ N).re = s (2 * a) (a * a + b * b) N
  | 0 => rfl
  | 1 => by show 2 * (1 * a - 0 * b) = 2 * a; lib_int
  | N + 2 => by
    rw [ZetaRec.trace_rec, split_seq a b (N + 1), split_seq a b N]; rfl

theorem inert_seq (P : Int) : ∀ M, s 0 P (2 * M) = 2 * ipow (-P) M ∧ s 0 P (2 * M + 1) = 0
  | 0 => ⟨by show (2 : Int) = 2 * 1; rfl, rfl⟩
  | M + 1 => by
    have ih := inert_seq P M
    constructor
    · show 0 * s 0 P (2 * M + 1) - P * s 0 P (2 * M) = 2 * (ipow (-P) M * -P)
      rw [ih.1, ih.2]; lib_int
    · show 0 * s 0 P (2 * M + 1 + 1) - P * s 0 P (2 * M + 1) = 0
      rw [ih.2]; lib_int

variable {R : Type} [DecidableEq R]

/-- **The local zeta function of y² = x³ − x at every odd prime, over every field of order p^(N+1).** -/
theorem zeta_all (m : Nat) (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = (2 * m + 1 + 1 + 1)) (F : FinField.FF R)
    (hchar : nsm F.K (2 * m + 1 + 1 + 1) F.K.one = F.K.zero)
    (hcast : ∀ z : Int, castZ F.K z = F.K.zero → ∃ w, z = Int.ofNat (2 * m + 1 + 1 + 1) * w)
    (N : Nat) (hq : Int.ofNat (2 * F.h + 1) = ipow (Int.ofNat (2 * m + 1 + 1 + 1)) (N + 1))
    (key : R → Nat) (hkey : ∀ x y, key x = key y → x = y) :
    -(sumK LibInt.intR (fun x => FinField.chi F (FinSign.f F x)) F.els) = s (-(sumK LibInt.intR (fun x => QChar.chi m (CMInert.cub (ring (2 * m + 1 + 1)) x)) (ConicSum.L m))) (Int.ofNat (2 * m + 1 + 1 + 1)) (N + 1) := by
  cases EveryPrime.nat_even_odd m with
  | inl h =>
    match h with
    | ⟨j, hj⟩ =>
      subst hj
      rw [InertFq.s1_inert j hpr, show (-0 : Int) = 0 from rfl]
      cases EveryPrime.nat_even_odd (N + 1) with
      | inl h2 =>
        match h2 with
        | ⟨M, hM⟩ =>
          rw [hM] at hq ⊢
          rw [InertAll.inert_even j hpr F M hq key hkey, (inert_seq _ M).1]
      | inr h2 =>
        match h2 with
        | ⟨M, hM⟩ =>
          rw [hM] at hq ⊢
          rw [InertAll.inert_odd j F M hq, (inert_seq _ M).2]
  | inr h =>
    match h with
    | ⟨k, hk⟩ =>
      subst hk
      match SplitAll.split_all k hpr F hchar hcast N hq key hkey with
      | ⟨a, b, hab, _, hS1, hSF⟩ =>
        rw [hSF, hS1, ← hab, split_seq]

end ZetaAll

#print axioms ZetaAll.s
#print axioms ZetaAll.split_seq
#print axioms ZetaAll.inert_seq
#print axioms ZetaAll.zeta_all
