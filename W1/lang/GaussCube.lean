/-
  lang/GaussCube — T43, cycle 161: the primary elements of norm p³ prime to p are π³ and π̄³.

  π = a + bi primary, a² + b² = p prime. If α = A + Bi is primary, N(α) = p³ and p ∤ A, then A = a³ − 3ab² = Re π³:
    unit_primary     u unit, z and u z primary ⇒ u = 1
    prim_pow         π^j primary
    cube_primary     the statement — GaussFactor gives α = u π^j π̄^(3−j); j = 1, 2 give p | A; j = 0, 3 give u = 1.
  With a(𝔽_{p³}) = 2A (CubeTrace) and p ∤ a(𝔽_{p³}) (ordinarity), this is a(𝔽_{p³}) = 2 Re π³ = a_p³ − 3p a_p.

  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import W1.lang.GaussFactor
import W1.lang.PrimaryUnique

namespace GaussCube

open FTAChain LibInt LibGcd FermatUnique GaussInt GaussFactor

theorem unit_primary (u z : GI) (hu : IsUnit u) (hz : Primary z) (huz : Primary (gmul u z)) : u = gone := by
  match hz, huz with
  | ⟨⟨e, he⟩, ⟨t, ht⟩⟩, ⟨⟨e', he'⟩, ⟨t', ht'⟩⟩ =>
    have hre : z.re = 2 * (2 * t - e) + 1 := by rw [show 2 * (2 * t - e) + 1 = 4 * t + 1 - 2 * e by lib_int, ← ht, he]; lib_int
    rcases hu with h | h | h | h
    · exact h
    · exfalso; subst h
      have h1 : -1 * z.re - 0 * z.im + (-1 * z.im + 0 * z.re) - 1 = 4 * t' := ht'
      apply PrimaryUnique.four_bad (-(t + t'))
      rw [show 4 * -(t + t') = -(4 * t) + -(4 * t') by lib_int, ← ht, ← h1]; lib_int
    · exfalso; subst h
      have h1 : 0 * z.im + 1 * z.re = 2 * e' := he'
      exact int_odd_ne_even _ e' (by rw [← hre, ← h1]; lib_int)
    · exfalso; subst h
      have h1 : 0 * z.im + -1 * z.re = 2 * e' := he'
      exact int_odd_ne_even _ (-e') (by rw [← hre, show 2 * -e' = -(2 * e') by lib_int, ← h1]; lib_int)

theorem prim_one : Primary gone := ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩

theorem prim_pow (x : GI) (hx : Primary x) : ∀ j, Primary (gpow x j)
  | 0 => prim_one
  | j + 1 => prim_mul _ _ (prim_pow x hx j) hx

theorem cube_re (x : GI) : (gpow x 3).re = x.re * x.re * x.re - 3 * (x.re * (x.im * x.im)) := by
  show ((1 * x.re - 0 * x.im) * x.re - (1 * x.im + 0 * x.re) * x.im) * x.re
    - ((1 * x.re - 0 * x.im) * x.im + (1 * x.im + 0 * x.re) * x.re) * x.im = _
  lib_int

theorem one_two (a b : Int) : gmul (gpow ⟨a, b⟩ 1) (gpow ⟨a, -b⟩ 2) = ⟨(a * a + b * b) * a, -((a * a + b * b) * b)⟩ := by
  apply gi_ext
  · show (1 * a - 0 * b) * ((1 * a - 0 * -b) * a - (1 * -b + 0 * a) * -b) - (1 * b + 0 * a) * ((1 * a - 0 * -b) * -b + (1 * -b + 0 * a) * a) = (a * a + b * b) * a
    lib_int
  · show (1 * a - 0 * b) * ((1 * a - 0 * -b) * -b + (1 * -b + 0 * a) * a) + (1 * b + 0 * a) * ((1 * a - 0 * -b) * a - (1 * -b + 0 * a) * -b) = -((a * a + b * b) * b)
    lib_int

theorem two_one (a b : Int) : gmul (gpow ⟨a, b⟩ 2) (gpow ⟨a, -b⟩ 1) = ⟨(a * a + b * b) * a, (a * a + b * b) * b⟩ := by
  apply gi_ext
  · show ((1 * a - 0 * b) * a - (1 * b + 0 * a) * b) * (1 * a - 0 * -b) - ((1 * a - 0 * b) * b + (1 * b + 0 * a) * a) * (1 * -b + 0 * a) = (a * a + b * b) * a
    lib_int
  · show ((1 * a - 0 * b) * a - (1 * b + 0 * a) * b) * (1 * -b + 0 * a) + ((1 * a - 0 * b) * b + (1 * b + 0 * a) * a) * (1 * a - 0 * -b) = (a * a + b * b) * b
    lib_int

/-- **Primary α of norm p³ with p ∤ Re α has Re α = Re π³.** -/
theorem cube_primary (p : Nat) (hp : ∀ d, Dv d (p + 1 + 1) → d = 1 ∨ d = p + 1 + 1) (a b : Int)
    (hab : a * a + b * b = Int.ofNat (p + 1 + 1)) (hπ : Primary ⟨a, b⟩) (x : GI) (hx : Primary x)
    (hN : gnorm x = ipow (Int.ofNat (p + 1 + 1)) 3) (hA : ¬ ∃ w, x.re = Int.ofNat (p + 1 + 1) * w) :
    x.re = a * a * a - 3 * (a * (b * b)) := by
  match factor p hp a b hab 3 x hN with
  | ⟨u, j, l, hu, hjl, hx'⟩ =>
    match j with
    | 0 =>
      have hl : l = 3 := (Nat.zero_add l).symm.trans hjl
      subst hl
      have hc : Primary (gmul (gpow ⟨a, b⟩ 0) (gpow ⟨a, -b⟩ 3)) :=
        prim_mul _ _ prim_one (prim_pow _ (prim_conj ⟨a, b⟩ hπ) 3)
      have h1 := unit_primary u _ hu hc (by rw [← hx']; exact hx)
      rw [hx', h1, gone_mul, show gpow ⟨a, b⟩ 0 = gone from rfl, gone_mul, cube_re]
      show a * a * a - 3 * (a * (-b * -b)) = _; lib_int
    | 3 =>
      have hl : l = 0 := add_cancel 3 l 0 (hjl.trans rfl)
      subst hl
      have hc : Primary (gmul (gpow ⟨a, b⟩ 3) (gpow ⟨a, -b⟩ 0)) := prim_mul _ _ (prim_pow _ hπ 3) prim_one
      have h1 := unit_primary u _ hu hc (by rw [← hx']; exact hx)
      rw [hx', h1, gone_mul, show gpow ⟨a, -b⟩ 0 = gone from rfl, gmul_comm, gone_mul, cube_re]
    | 1 =>
      have hl : l = 2 := Nat.succ.inj ((Nat.add_comm l 1).trans hjl)
      subst hl
      exfalso; apply hA
      refine ⟨u.re * a + u.im * b, ?_⟩
      rw [hx', one_two, ← hab]
      show u.re * ((a * a + b * b) * a) - u.im * -((a * a + b * b) * b) = _; lib_int
    | 2 =>
      have hl : l = 1 := Nat.succ.inj (Nat.succ.inj ((show l + 1 + 1 = 2 + l by lib_nat).trans hjl))
      subst hl
      exfalso; apply hA
      refine ⟨u.re * a - u.im * b, ?_⟩
      rw [hx', two_one, ← hab]
      show u.re * ((a * a + b * b) * a) - u.im * ((a * a + b * b) * b) = _; lib_int
    | j + 4 =>
      exfalso
      exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj ((show j + l + 1 + 1 + 1 + 1 = j + 4 + l by lib_nat).trans hjl))))

end GaussCube

#print axioms GaussCube.unit_primary
#print axioms GaussCube.prim_one
#print axioms GaussCube.prim_pow
#print axioms GaussCube.cube_re
#print axioms GaussCube.one_two
#print axioms GaussCube.two_one
#print axioms GaussCube.cube_primary
