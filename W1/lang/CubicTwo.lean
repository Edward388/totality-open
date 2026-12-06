/-
  lang/CubicTwo — T43, cycle 216: Gauss's cubic character of 2.

  p = 6n + 7, χ the cubic character of 𝔽_p, J = J(χ, χ) = a + bω (N(J) = p, J ≡ −1 mod 3). CubicRecip at the inert prime q = 2
  (k = 0) says χ(2) = J in 𝔽₂[ω]. If 2 is a cube mod p, J ≡ 1 (mod 2), so 2 | b; with 3 | b (JacobiPrimary), b = 6t and
      p = a² − ab + b² = (a − 3t)² + 27t²:
    cast_zero_gen    castZ x = 0 in ℤ/(m + 1) ⇒ (m + 1) | x
    chi_two          φ(χ(2)) = φ(J) in 𝔽₂[ω]
    cubic_two        2 a cube mod p ⇒ p = x² + 27y²
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import W1.lang.CubicRecip
import W1.lang.HeckeMult
import W1.lang.StrongMult1
import W1.lang.JacobiPrimary
import W1.lang.EisenUnique
import W1.lang.EisenAp
import W1.lang.CubeAp

namespace CubicTwo

open FTAChain ZMod DetChain Frobenius CubicChar JacobiSum JacobiNorm CubicRecip LibGcd
open LibRing (castZ castN)

theorem cast_zero_gen (m : Nat) (x : Int) (h : castZ (ring m) x = (ring m).zero) : IDv (Int.ofNat (m + 1)) x := by
  apply (HeckeMult.idv_iff m x).mpr
  cases x with
  | ofNat t =>
    have : mk m t = (ring m).zero := (IntCast.castN_mk _ t).symm.trans h
    exact congrArg Subtype.val this
  | negSucc t =>
    have h1 : (ring m).neg (mk m (t + 1)) = (ring m).zero := by rw [← IntCast.castN_mk]; exact h
    have h2 : mk m (t + 1) = (ring m).zero := by
      calc mk m (t + 1) = (ring m).neg ((ring m).neg (mk m (t + 1))) := by lib_ring
        _ = (ring m).zero := by rw [h1]; lib_ring
    exact congrArg Subtype.val h2

variable (n : Nat)

theorem two_ne (_hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) :
    nsm (ring (6 * n + 5 + 1)) (0 + 1 + 1) (ring (6 * n + 5 + 1)).one ≠ (ring (6 * n + 5 + 1)).zero := fun e => by
  apply Eisen.two_ne_zero' (6 * n + 5) (by rw [show 6 * n + 5 = (6 * n + 3) + 2 by lib_nat]; exact Nat.le_add_left 2 _)
  rw [← e]; show _ = (ring (6 * n + 5 + 1)).add ((ring (6 * n + 5 + 1)).add (ring (6 * n + 5 + 1)).zero (ring (6 * n + 5 + 1)).one) (ring (6 * n + 5 + 1)).one
  lib_ring

/-- **χ(2) = J in 𝔽₂[ω].** -/
theorem chi_two (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1))
    (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) :
    ph (ring (3 * 0 + 1)) (chi3 n w (nsm (ring (6 * n + 5 + 1)) (3 * 0 + 1 + 1) (ring (6 * n + 5 + 1)).one)) = ph (ring (3 * 0 + 1)) (J n w) := by
  rw [cubic_recip_inert n 0 hpr (fun d h => StrongMult1.two_prime d h) w hw1 hw3 (two_ne n hpr)]
  show (Cyclo3.cyc3 (ring (3 * 0 + 1))).mul ((Cyclo3.cyc3 (ring (3 * 0 + 1))).mul (Cyclo3.cyc3 (ring (3 * 0 + 1))).one (ph (ring (3 * 0 + 1)) (J n w))) (Cyclo3.cyc3 (ring (3 * 0 + 1))).one = _
  lib_ring

/-- **Gauss**: if 2 is a cube mod p ≡ 1 (mod 3), then p = x² + 27y². -/
theorem cubic_two (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1))
    (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one)
    (h2 : chi3 n w (nsm (ring (6 * n + 5 + 1)) (3 * 0 + 1 + 1) (ring (6 * n + 5 + 1)).one) = (1, 0)) :
    ∃ x y : Int, x * x + 27 * (y * y) = Int.ofNat (6 * n + 5 + 1 + 1) := by
  have hc := chi_two n hpr w hw1 hw3
  rw [h2] at hc
  have hb2 : castZ (ring (3 * 0 + 1)) (J n w).2 = (ring (3 * 0 + 1)).zero := (congrArg Prod.snd hc).symm
  match cast_zero_gen (3 * 0 + 1) _ hb2, cast_zero_gen 2 _ (JacobiPrimary.jacobi_primary n hpr w hw1 hw3).2 with
  | ⟨u, hu⟩, ⟨v, hv⟩ =>
    have huv : 2 * u = 3 * v := by
      have e1 : (J n w).2 = 2 * u := hu
      have e2 : (J n w).2 = 3 * v := hv
      rw [← e1, ← e2]
    match GaussInt.int_even_odd v with
    | Or.inl ⟨t, ht⟩ =>
      have hb : (J n w).2 = 6 * t := by rw [show (J n w).2 = 3 * v from hv, ht]; lib_int
      refine ⟨(J n w).1 - 3 * t, t, ?_⟩
      rw [← jacobi_norm n hpr w hw1 hw3, hb]; lib_int
    | Or.inr ⟨t, ht⟩ =>
      exfalso
      exact GaussInt.int_odd_ne_even (3 * t + 1) u (by rw [show 2 * (3 * t + 1) + 1 = 3 * v by rw [ht]; lib_int, ← huv])

theorem not3 (B m k : Int) (h1 : B = 3 * k) (h2 : B = 3 * m + 2) : False :=
  EisenAp.three_ne_r (k - m) 2 (fun e => Nat.noConfusion e) (Nat.lt_succ_self 2) (show (3 : Int) * (k - m) = 2 by rw [show (3 : Int) * (k - m) = 3 * k - 3 * m by lib_int, ← h1, h2]; lib_int)

theorem cast_even (c : Int) : castZ (ring (3 * 0 + 1)) (2 * c) = (ring (3 * 0 + 1)).zero := by
  rw [HasseDavenport.castZ_mul, show (2 : Int) = Int.ofNat (0 + 1 + 1) from rfl, CubeAp.castP, zero_mul']

theorem cast_odd (c : Int) : castZ (ring (3 * 0 + 1)) (2 * c + 1) = (ring (3 * 0 + 1)).one := by
  rw [IntCast.castZ_add, cast_even]; show (ring (3 * 0 + 1)).add (ring (3 * 0 + 1)).zero ((ring (3 * 0 + 1)).add (ring (3 * 0 + 1)).one (ring (3 * 0 + 1)).zero) = _; lib_ring

/-- **Gauss, converse**: if p = x² + 27y² then 2 is a cube mod p. -/
theorem cubic_two_conv (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) (x y : Int) (hxy : x * x + 27 * (y * y) = Int.ofNat (6 * n + 5 + 1 + 1)) :
    chi3 n w (nsm (ring (6 * n + 5 + 1)) (3 * 0 + 1 + 1) (ring (6 * n + 5 + 1)).one) = (1, 0) := by
  have hN := jacobi_norm n hpr w hw1 hw3
  have hP := JacobiPrimary.jacobi_primary n hpr w hw1 hw3
  generalize hJ : J n w = Jw at hN hP
  match Jw, hJ with
  | (a, b), hJ =>
  have hN' : a * a - a * b + b * b = Int.ofNat (6 * n + 5 + 1 + 1) := hN
  -- 3 | b, a ≡ −1 (mod 3)
  match cast_zero_gen 2 b hP.2, cast_zero_gen 2 (a + 1) (by rw [IntCast.castZ_add, hP.1]; show (ring 2).add _ ((ring 2).add (ring 2).one (ring 2).zero) = _; lib_ring) with
  | ⟨kb, hkb⟩, ⟨ka, hka⟩ =>
  have hb3 : b = 3 * kb := hkb
  have ha3 : a = 3 * (ka - 1) + 2 := by rw [show a = (a + 1) - 1 by lib_int, show a + 1 = 3 * ka from hka]; lib_int
  have hx3 : x * x + 3 * ((3 * y) * (3 * y)) = Int.ofNat (6 * n + 5 + 1 + 1) := by rw [← hxy]; lib_int
  -- an associate A + 2B₀ω with norm p forces 3 | B₀
  have assoc : ∀ A B0 : Int, A * A - A * (2 * B0) + (2 * B0) * (2 * B0) = Int.ofNat (6 * n + 5 + 1 + 1) → ∃ k, 2 * B0 = 3 * k := fun A B0 h => by
    have h1 : (A - B0) * (A - B0) + 3 * (B0 * B0) = Int.ofNat (6 * n + 5 + 1) + 1 := by rw [← show Int.ofNat (6 * n + 5 + 1 + 1) = Int.ofNat (6 * n + 5 + 1) + 1 from rfl, ← h]; lib_int
    have hu := EisenUnique.eisen_unique (6 * n + 5) hpr (fun e => Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj e)))) x (3 * y) (A - B0) B0 hx3 h1
    have e3 : 3 * (B0 * B0) = 3 * ((3 * y) * (3 * y)) := by
      have := h1.trans hx3.symm
      rw [hu] at this
      calc 3 * (B0 * B0) = (x * x + 3 * (B0 * B0)) - x * x := by lib_int
        _ = 3 * ((3 * y) * (3 * y)) := by rw [this]; lib_int
    have e4 : (B0 - 3 * y) * (B0 + 3 * y) = 0 := by
      have : 3 * ((B0 - 3 * y) * (B0 + 3 * y)) = 0 := by rw [show 3 * ((B0 - 3 * y) * (B0 + 3 * y)) = 3 * (B0 * B0) - 3 * ((3 * y) * (3 * y)) by lib_int, e3]; lib_int
      cases LibInt.int_noZD _ _ this with
      | inl h => exact absurd h (fun e => Nat.noConfusion (Int.ofNat.inj e))
      | inr h => exact h
    cases LibInt.int_noZD _ _ e4 with
    | inl h => exact ⟨2 * y, by rw [show B0 = (B0 - 3 * y) + 3 * y by lib_int, show B0 - 3 * y = 0 from h]; lib_int⟩
    | inr h => exact ⟨-2 * y, by rw [show B0 = (B0 + 3 * y) - 3 * y by lib_int, show B0 + 3 * y = 0 from h]; lib_int⟩
  -- b is even
  have hbe : ∃ c, b = 2 * c := by
    match GaussInt.int_even_odd b with
    | Or.inl h => exact h
    | Or.inr ⟨c, hc⟩ =>
      exfalso
      match GaussInt.int_even_odd a with
      | Or.inr ⟨d, hd⟩ =>
        -- ωJ = −b + (a − b)ω, a − b even
        match assoc (-b) (d - c) (by rw [show 2 * (d - c) = a - b by rw [hd, hc]; lib_int, ← hN']; lib_int) with
        | ⟨k, hk⟩ => exact not3 (2 * (d - c)) (ka - 1 - kb) k hk (by rw [show 2 * (d - c) = a - b by rw [hd, hc]; lib_int, ha3, hb3]; lib_int)
      | Or.inl ⟨d, hd⟩ =>
        -- ω²J = (b − a) + (−a)ω, −a even
        match assoc (b - a) (-d) (by rw [show 2 * (-d) = -a by rw [hd]; lib_int, ← hN']; lib_int) with
        | ⟨k, hk⟩ => exact not3 (-(2 * (-d))) (ka - 1) (-k) (by rw [hk]; lib_int) (by rw [show -(2 * (-d)) = a by rw [hd]; lib_int, ha3])
  match hbe with
  | ⟨c, hc⟩ =>
  have hao : ∃ d, a = 2 * d + 1 := by
    match GaussInt.int_even_odd a with
    | Or.inr h => exact h
    | Or.inl ⟨d, hd⟩ =>
      exfalso
      have hp' : Int.ofNat (6 * n + 5 + 1 + 1) = 2 * (3 * Int.ofNat n + 3) + 1 := by show 6 * Int.ofNat n + 5 + 1 + 1 = _; lib_int
      exact GaussInt.int_odd_ne_even (3 * Int.ofNat n + 3) (2 * d * d - 2 * d * c + 2 * c * c) (by rw [← hp', ← hN', hd, hc]; lib_int)
  match hao with
  | ⟨d, hd⟩ =>
  have hph : ph (ring (3 * 0 + 1)) (J n w) = (Cyclo3.cyc3 (ring (3 * 0 + 1))).one := by
    rw [hJ]; apply Prod.ext
    · show castZ (ring (3 * 0 + 1)) a = (ring (3 * 0 + 1)).one; rw [hd]; exact cast_odd d
    · show castZ (ring (3 * 0 + 1)) b = (ring (3 * 0 + 1)).zero; rw [hc]; exact cast_even c
  have hc2 := chi_two n hpr w hw1 hw3
  rw [hph] at hc2
  have h20 : nsm (ring (6 * n + 5 + 1)) (3 * 0 + 1 + 1) (ring (6 * n + 5 + 1)).one ≠ (ring (6 * n + 5 + 1)).zero := two_ne n hpr
  match exists_i n hpr w hw1 hw3 _ h20 with
  | ⟨i, hi, ei⟩ =>
    rw [val_of n hpr w hw1 hw3 _ h20 i hi ei] at hc2 ⊢
    match i, hi with
    | 0, _ => rfl
    | 1, _ => exact absurd (congrArg Prod.fst hc2) (fun e => Nat.noConfusion (congrArg Subtype.val e))
    | 2, _ => exact absurd (congrArg Prod.snd hc2) (fun e => Nat.noConfusion (congrArg Subtype.val e))
    | k + 3, hk => exact absurd hk (fun h => Nat.lt_irrefl 3 (Nat.lt_of_le_of_lt (Nat.le_add_left 3 k) h))

end CubicTwo

#print axioms CubicTwo.cast_zero_gen
#print axioms CubicTwo.two_ne
#print axioms CubicTwo.chi_two
#print axioms CubicTwo.cubic_two
#print axioms CubicTwo.not3
#print axioms CubicTwo.cast_even
#print axioms CubicTwo.cast_odd
#print axioms CubicTwo.cubic_two_conv
