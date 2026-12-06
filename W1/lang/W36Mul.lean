/-
  lang/W36Mul — T47/T50, cycle 621: **the Hecke character of 36a as a multiplicative weight on ℤ[ω]**.
  S = {x + y√−3 : x ≡ 1 (mod 3), x + y odd} ⊂ ℤ[√−3] ⊂ ℤ[ω]; in the basis 1, ω this is z = (x + y, 2y):
    InS z :⇔ 2 | z.2, 2 | z.1 − 1, 3 | 2z.1 − z.2 − 2.
    unit_list     N(u) = 1 ⇒ u ∈ {±1, ±ω, ±ω²}
    ins_mul       S is closed under products
    ins_unique    γ, wγ ∈ S, N(w) = 1 ⇒ w = 1                     (parity for ±ω, ±ω²; mod 3 for −1)
    ins_exists    N(α) odd and prime to 3 ⇒ uα ∈ S for a unit u     (normalize3, then ω^j by parity)
    ins_norm      z ∈ S ⇒ N(z) odd and prime to 3
    W36           the S-associate (0 if none);  w36_mul   W36(αβ) = W36(α)W36(β) for all α, β
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import W1.lang.EisInert3

namespace W36Mul

open FTAChain DetChain LibInt LibGcd YMChain FiniteRecChain Frobenius EisEuclid EisPrim EisUnique3 EisPrime3 HeckeMult3

theorem two_cancel_int (a c : Int) (h : 2 * a = 2 * c) : a = c := by
  have h0 : 2 * (a + -c) = 0 := by rw [show 2 * (a + -c) = 2 * a + -(2 * c) by lib_int, h]; lib_int
  cases int_noZD _ _ h0 with
  | inl e => exact absurd e (fun e => Nat.noConfusion (Int.ofNat.inj e))
  | inr e => calc a = (a + -c) + c := by lib_int
      _ = c := by rw [e]; show (0 : Int) + c = c; lib_int

theorem abs_one (a : Int) (h : Int.natAbs a = 1) : a = 1 ∨ a = -1 := by
  cases EisEuclid.sgn a with
  | inl e => exact Or.inl (by rw [e, h]; rfl)
  | inr e => exact Or.inr (by rw [e, h]; rfl)

theorem nat_sq_le1 (B : Nat) (h : 3 * (B * B) ≤ 4) : B = 0 ∨ B = 1 := by
  match B with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr rfl
  | B + 2 =>
    exfalso
    have : 12 ≤ 3 * ((B + 2) * (B + 2)) := by
      rw [show 3 * ((B + 2) * (B + 2)) = 12 + (3 * (B * B) + 12 * B) by lib_nat]; exact Nat.le_add_right _ _
    exact Nat.not_succ_le_zero 7 (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_trans this h)))))

theorem nat_sq_one (A : Nat) (h : A * A = 1) : A = 1 := by
  match A with
  | 0 => exact Nat.noConfusion h
  | 1 => rfl
  | A + 2 => exfalso; rw [show (A + 2) * (A + 2) = (A * A + 4 * A + 3) + 1 by lib_nat] at h; exact Nat.noConfusion (Nat.succ.inj h)

/-- **The six units.** -/
theorem unit_list (w : Int × Int) (h : en w = 1) :
    w = (1, 0) ∨ w = (-1, 0) ∨ w = (0, 1) ∨ w = (0, -1) ∨ w = (1, 1) ∨ w = (-1, -1) := by
  obtain ⟨a, b⟩ := w
  have h' : a * a + -(a * b) + b * b = 1 := h
  have h4 : Int.ofNat (Int.natAbs (2 * a + -b) * Int.natAbs (2 * a + -b) + 3 * (Int.natAbs b * Int.natAbs b)) = Int.ofNat 4 := by
    show Int.ofNat (Int.natAbs (2 * a + -b) * Int.natAbs (2 * a + -b)) + 3 * Int.ofNat (Int.natAbs b * Int.natAbs b) = 4
    rw [GaussEuclid.nas, GaussEuclid.nas]
    calc _ = 4 * (a * a + -(a * b) + b * b) := by lib_int
      _ = 4 := by rw [h']; rfl
  have h4' := Int.ofNat.inj h4
  have hB := nat_sq_le1 _ (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq h4'))
  cases hB with
  | inl b0 =>
    have bz : b = 0 := GaussEuclid.natAbs_zero b b0
    rw [bz] at h'
    have hA : Int.natAbs a * Int.natAbs a = 1 := Int.ofNat.inj (by rw [GaussEuclid.nas]; show a * a = 1; rw [← h']; lib_int)
    rcases abs_one a (nat_sq_one _ hA) with e | e
    · exact Or.inl (by rw [e, bz])
    · exact Or.inr (Or.inl (by rw [e, bz]))
  | inr b1 =>
    rw [b1] at h4'
    have hT : Int.natAbs (2 * a + -b) * Int.natAbs (2 * a + -b) = 1 := by
      have : Int.natAbs (2 * a + -b) * Int.natAbs (2 * a + -b) + 3 = 1 + 3 := h4'
      exact Nat.succ.inj (Nat.succ.inj (Nat.succ.inj this))
    rcases abs_one b b1 with eb | eb <;> rcases abs_one _ (nat_sq_one _ hT) with et | et
    · -- b = 1, 2a − 1 = 1
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [eb, two_cancel_int a 1 (by rw [eb] at et; calc 2 * a = (2 * a + -1) + 1 := by lib_int
                                                                                          _ = 2 * 1 := by rw [et]; rfl)])))))
    · -- b = 1, 2a − 1 = −1: a = 0
      exact Or.inr (Or.inr (Or.inl (by rw [eb, two_cancel_int a 0 (by rw [eb] at et; calc 2 * a = (2 * a + -1) + 1 := by lib_int
                                                                              _ = 2 * 0 := by rw [et]; rfl)])))
    · -- b = −1, 2a + 1 = 1: a = 0
      exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [eb, two_cancel_int a 0 (by rw [eb] at et; calc 2 * a = (2 * a + -(-1)) + -1 := by lib_int
                                                                                   _ = 2 * 0 := by rw [et]; rfl)]))))
    · -- b = −1, 2a + 1 = −1: a = −1
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [eb, two_cancel_int a (-1) (by rw [eb] at et; calc 2 * a = (2 * a + -(-1)) + -1 := by lib_int
                                                                                            _ = 2 * -1 := by rw [et]; rfl)])))))

def InS (z : Int × Int) : Prop := IDv 2 z.2 ∧ IDv 2 (z.1 - 1) ∧ IDv 3 (2 * z.1 - z.2 - 2)

theorem ins_iff (z : Int × Int) :
    (ZMod.md 1 (Int.natAbs z.2) = 0 ∧ ZMod.md 1 (Int.natAbs (z.1 - 1)) = 0 ∧ ZMod.md 2 (Int.natAbs (2 * z.1 - z.2 - 2)) = 0) ↔ InS z :=
  ⟨fun ⟨h1, h2, h3⟩ => ⟨(HeckeMult.idv_iff 1 _).mpr h1, (HeckeMult.idv_iff 1 _).mpr h2, (HeckeMult.idv_iff 2 _).mpr h3⟩,
   fun ⟨h1, h2, h3⟩ => ⟨(HeckeMult.idv_iff 1 _).mp h1, (HeckeMult.idv_iff 1 _).mp h2, (HeckeMult.idv_iff 2 _).mp h3⟩⟩

instance (z : Int × Int) : Decidable (InS z) := decidable_of_iff _ (ins_iff z)

theorem mul1 (u z : Int × Int) : ((Cyclo3.cyc3 LibInt.intR).mul u z).1 = u.1 * z.1 + -(u.2 * z.2) := rfl
theorem mul2 (u z : Int × Int) : ((Cyclo3.cyc3 LibInt.intR).mul u z).2 = u.1 * z.2 + u.2 * z.1 + -(u.2 * z.2) := rfl

/-- **S is closed under products.** -/
theorem ins_mul (z w : Int × Int) (hz : InS z) (hw : InS w) : InS ((Cyclo3.cyc3 LibInt.intR).mul z w) := by
  obtain ⟨a, b⟩ := z
  obtain ⟨c, d⟩ := w
  obtain ⟨⟨s, hs⟩, ⟨r, hr⟩, ⟨k, hk⟩⟩ := hz
  obtain ⟨⟨s', hs'⟩, ⟨r', hr'⟩, ⟨k', hk'⟩⟩ := hw
  have hs0 : b = 2 * s := hs
  have hs0' : d = 2 * s' := hs'
  have hr0 : a = 2 * r + 1 := by calc a = (a - 1) + 1 := by lib_int
    _ = 2 * r + 1 := by rw [show a - 1 = 2 * r from hr]
  have hr0' : c = 2 * r' + 1 := by calc c = (c - 1) + 1 := by lib_int
    _ = 2 * r' + 1 := by rw [show c - 1 = 2 * r' from hr']
  have hk0 : 2 * a - b - 2 = 3 * k := hk
  have hk0' : 2 * c - d - 2 = 3 * k' := hk'
  refine ⟨⟨(2 * r + 1) * s' + s * (2 * r' + 1) + -(2 * s * s'), ?_⟩, ⟨2 * r * r' + r + r' + -(2 * s * s'), ?_⟩, ⟨k * (c - s') + k' + -(2 * s * s'), ?_⟩⟩
  · rw [mul2]; show a * d + b * c + -(b * d) = _; rw [hr0, hs0, hr0', hs0']; lib_int
  · rw [mul1]; show a * c + -(b * d) - 1 = _; rw [hr0, hs0, hr0', hs0']; lib_int
  · rw [mul1, mul2]; show 2 * (a * c + -(b * d)) - (a * d + b * c + -(b * d)) - 2 = _
    calc 2 * (a * c + -(b * d)) - (a * d + b * c + -(b * d)) - 2
        = (2 * a - b - 2) * (c - s') + (2 * c - d - 2) + -(6 * s * s') + (d - 2 * s') * (1 - a - b) + (b - 2 * s) * -(3 * s') := by lib_int
      _ = 3 * k * (c - s') + 3 * k' + -(6 * s * s') := by rw [hk0, hk0', hs0, hs0']; lib_int
      _ = _ := by lib_int

theorem no3m (x : Int) (r : Int) (h : 3 * x = r) (hr : r = 1 ∨ r = 2 ∨ r = -1 ∨ r = -2 ∨ r = 4 ∨ r = -4 ∨ r = 8) : False := by
  rcases hr with e | e | e | e | e | e | e
  · exact (no3 x).1 (h.trans e)
  · exact (no3 x).2 (h.trans e)
  · exact (no3 (-x)).1 (by rw [show 3 * -x = -(3 * x) by lib_int, h, e]; rfl)
  · exact (no3 (-x)).2 (by rw [show 3 * -x = -(3 * x) by lib_int, h, e]; rfl)
  · exact (no3 (x + -1)).1 (by rw [show 3 * (x + -1) = 3 * x + -3 by lib_int, h, e]; rfl)
  · exact (no3 (-x + -1)).1 (by rw [show 3 * (-x + -1) = -(3 * x) + -3 by lib_int, h, e]; rfl)
  · exact (no3 (x + -2)).2 (by rw [show 3 * (x + -2) = 3 * x + -6 by lib_int, h, e]; rfl)

/-- **Uniqueness of the S-associate.** -/
theorem ins_unique (γ w : Int × Int) (hγ : InS γ) (hw : en w = 1) (h : InS ((Cyclo3.cyc3 LibInt.intR).mul w γ)) : w = (Cyclo3.cyc3 LibInt.intR).one := by
  obtain ⟨a, b⟩ := γ
  obtain ⟨⟨s, hs⟩, ⟨r, hr⟩, ⟨k, hk⟩⟩ := hγ
  have hs0 : b = 2 * s := hs
  have hr0 : a = 2 * r + 1 := by calc a = (a - 1) + 1 := by lib_int
    _ = 2 * r + 1 := by rw [show a - 1 = 2 * r from hr]
  have hk0 : 2 * a - b - 2 = 3 * k := hk
  obtain ⟨⟨s2, hs2⟩, ⟨r2, hr2⟩, ⟨k2, hk2⟩⟩ := h
  rw [mul2] at hs2
  rw [mul1] at hr2
  rw [mul1, mul2] at hk2
  rcases unit_list w hw with e | e | e | e | e | e <;> rw [e] at hs2 hr2 hk2
  · rw [e]; rfl
  · -- −1: mod 3
    exfalso
    have h2 : -1 * (2 * a - b - 2) + -4 = 3 * k2 := by rw [← hk2]; show _ = 2 * (-1 * a + -(0 * b)) - (-1 * b + 0 * a + -(0 * b)) - 2; lib_int
    rw [hk0] at h2
    exact no3m (k2 + k) (-4) (by rw [show 3 * (k2 + k) = 3 * k2 + 3 * k by lib_int, ← h2]; lib_int) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  · -- ω: second coordinate a − b
    exfalso
    exact GaussInt.int_odd_ne_even (r + -s) s2 (by rw [← hs2]; show _ = 0 * b + 1 * a + -(1 * b); rw [hr0, hs0]; lib_int)
  · -- −ω: −a + b
    exfalso
    exact GaussInt.int_odd_ne_even (r + -s) (-s2) (by rw [show 2 * -s2 = -(2 * s2) by lib_int, ← hs2]; show _ = -(0 * b + -1 * a + -(-1 * b)); rw [hr0, hs0]; lib_int)
  · -- −ω²: a
    exfalso
    exact GaussInt.int_odd_ne_even r s2 (by rw [← hs2]; show _ = 1 * b + 1 * a + -(1 * b); rw [hr0]; lib_int)
  · -- ω²: −a
    exfalso
    exact GaussInt.int_odd_ne_even r (-s2) (by rw [show 2 * -s2 = -(2 * s2) by lib_int, ← hs2]; show _ = -(-1 * b + -1 * a + -(-1 * b)); rw [hr0]; lib_int)

theorem ins_norm (z : Int × Int) (hz : InS z) : (∃ k, en z = 2 * k + 1) ∧ C3 (en z) := by
  obtain ⟨a, b⟩ := z
  obtain ⟨⟨s, hs⟩, ⟨r, hr⟩, ⟨k, hk⟩⟩ := hz
  have hs0 : b = 2 * s := hs
  have hr0 : a = 2 * r + 1 := by calc a = (a - 1) + 1 := by lib_int
    _ = 2 * r + 1 := by rw [show a - 1 = 2 * r from hr]
  have hk0 : 2 * a - b - 2 = 3 * k := hk
  have hen : en (a, b) = a * a + -(a * b) + b * b := rfl
  refine ⟨⟨2 * r * r + 2 * r + -(2 * r * s) + -s + 2 * s * s, by rw [hen, hr0, hs0]; lib_int⟩, ?_⟩
  have h4 : 4 * en (a, b) = (3 * k + 2) * (3 * k + 2) + 3 * (b * b) := by
    rw [hen, ← show 2 * a - b - 2 + 2 = 3 * k + 2 by rw [hk0]]; lib_int
  obtain ⟨q, hq | hq | hq⟩ := res3 (en (a, b))
  · exfalso; rw [hq] at h4
    exact no3m (4 * q + -(3 * k * k) + -(4 * k) + -(b * b)) 4 (by rw [show 3 * (4 * q + -(3 * k * k) + -(4 * k) + -(b * b)) = 4 * (3 * q) + -((3 * k + 2) * (3 * k + 2) + 3 * (b * b)) + 4 by lib_int, h4]; lib_int) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  · exact ⟨q, Or.inl hq⟩
  · exfalso; rw [hq] at h4
    exact no3m (4 * q + -(3 * k * k) + -(4 * k) + -(b * b)) 8 (by rw [show 3 * (4 * q + -(3 * k * k) + -(4 * k) + -(b * b)) = 4 * (3 * q + -1) + -((3 * k + 2) * (3 * k + 2) + 3 * (b * b)) + 8 by lib_int, h4]; lib_int) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))

/-- **Existence of the S-associate** when N(α) is prime to 6. -/
theorem ins_exists (α : Int × Int) (hodd : ∃ k, en α = 2 * k + 1) (h3 : C3 (en α)) : ∃ u, en u = 1 ∧ InS ((Cyclo3.cyc3 LibInt.intR).mul u α) := by
  obtain ⟨u, hu, hp⟩ := normalize3 α h3
  have hen : en ((Cyclo3.cyc3 LibInt.intR).mul u α) = en α := by rw [en_mul, hu]; lib_int
  generalize hγ : (Cyclo3.cyc3 LibInt.intR).mul u α = γ at hp hen
  obtain ⟨a, b⟩ := γ
  obtain ⟨e, f, he, hf⟩ := hp
  have he0 : a = 3 * e + 1 := he
  have hf0 : b = 3 * f := hf
  obtain ⟨K, hK⟩ := hodd
  have hN : a * a + -(a * b) + b * b = 2 * K + 1 := by rw [← hK, ← hen]; rfl
  rcases GaussInt.int_even_odd a with ⟨ra, ha⟩ | ⟨ra, ha⟩ <;> rcases GaussInt.int_even_odd b with ⟨rb, hb⟩ | ⟨rb, hb⟩
  · exfalso; exact GaussInt.int_odd_ne_even K (2 * ra * ra + -(2 * ra * rb) + 2 * rb * rb) (by rw [← hN, ha, hb]; lib_int)
  · -- a even, b odd: ω²
    refine ⟨(Cyclo3.cyc3 LibInt.intR).mul (-1, -1) u, by rw [en_mul, hu]; rfl, ?_⟩
    rw [show (Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul (-1, -1) u) α = (Cyclo3.cyc3 LibInt.intR).mul (-1, -1) ((Cyclo3.cyc3 LibInt.intR).mul u α) by lib_ring, hγ]
    refine ⟨⟨-ra, ?_⟩, ⟨rb + -ra, ?_⟩, ⟨2 * f + -e + -1, ?_⟩⟩
    · rw [mul2]; show -1 * b + -1 * a + -(-1 * b) = _; rw [ha]; lib_int
    · rw [mul1]; show -1 * a + -(-1 * b) - 1 = _; rw [ha, hb]; lib_int
    · rw [mul1, mul2]; show 2 * (-1 * a + -(-1 * b)) - (-1 * b + -1 * a + -(-1 * b)) - 2 = _; rw [he0, hf0]; lib_int
  · -- a odd, b even: itself
    refine ⟨u, hu, ?_⟩
    rw [hγ]
    refine ⟨⟨rb, hb⟩, ⟨ra, by show a - 1 = 2 * ra; rw [ha]; lib_int⟩, ⟨2 * e + -f, by show 2 * a - b - 2 = _; rw [he0, hf0]; lib_int⟩⟩
  · -- both odd: ω
    refine ⟨(Cyclo3.cyc3 LibInt.intR).mul (0, 1) u, by rw [en_mul, hu]; rfl, ?_⟩
    rw [show (Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul (0, 1) u) α = (Cyclo3.cyc3 LibInt.intR).mul (0, 1) ((Cyclo3.cyc3 LibInt.intR).mul u α) by lib_ring, hγ]
    refine ⟨⟨ra + -rb, ?_⟩, ⟨-rb + -1, ?_⟩, ⟨-f + -e + -1, ?_⟩⟩
    · rw [mul2]; show 0 * b + 1 * a + -(1 * b) = _; rw [ha, hb]; lib_int
    · rw [mul1]; show 0 * a + -(1 * b) - 1 = _; rw [hb]; lib_int
    · rw [mul1, mul2]; show 2 * (0 * a + -(1 * b)) - (0 * b + 1 * a + -(1 * b)) - 2 = _; rw [he0, hf0]; lib_int

def W36 (z : Int × Int) : Int × Int :=
  if InS z then z else
  if InS ((Cyclo3.cyc3 LibInt.intR).mul (0, 1) z) then (Cyclo3.cyc3 LibInt.intR).mul (0, 1) z else
  if InS ((Cyclo3.cyc3 LibInt.intR).mul (-1, -1) z) then (Cyclo3.cyc3 LibInt.intR).mul (-1, -1) z else
  if InS ((Cyclo3.cyc3 LibInt.intR).mul (-1, 0) z) then (Cyclo3.cyc3 LibInt.intR).mul (-1, 0) z else
  if InS ((Cyclo3.cyc3 LibInt.intR).mul (0, -1) z) then (Cyclo3.cyc3 LibInt.intR).mul (0, -1) z else
  if InS ((Cyclo3.cyc3 LibInt.intR).mul (1, 1) z) then (Cyclo3.cyc3 LibInt.intR).mul (1, 1) z else (Cyclo3.cyc3 LibInt.intR).zero

theorem same_assoc (z u v : Int × Int) (hu : en u = 1) (hv : en v = 1) (h1 : InS ((Cyclo3.cyc3 LibInt.intR).mul u z)) (h2 : InS ((Cyclo3.cyc3 LibInt.intR).mul v z)) :
    (Cyclo3.cyc3 LibInt.intR).mul v z = (Cyclo3.cyc3 LibInt.intR).mul u z := by
  have hcu : (Cyclo3.cyc3 LibInt.intR).mul (cj u) u = (Cyclo3.cyc3 LibInt.intR).one := by rw [(Cyclo3.cyc3 LibInt.intR).mul_comm, mul_cj, hu]; rfl
  have hw : en ((Cyclo3.cyc3 LibInt.intR).mul v (cj u)) = 1 := by rw [en_mul, en_cj, hu, hv]; rfl
  have e : (Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul v (cj u)) ((Cyclo3.cyc3 LibInt.intR).mul u z) = (Cyclo3.cyc3 LibInt.intR).mul v z := by
    rw [show (Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul v (cj u)) ((Cyclo3.cyc3 LibInt.intR).mul u z) = (Cyclo3.cyc3 LibInt.intR).mul v ((Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul (cj u) u) z) by lib_ring, hcu]; lib_ring
  have w1 := ins_unique _ _ h1 hw (by rw [e]; exact h2)
  rw [← e, w1]; lib_ring

theorem w36_eq (z u : Int × Int) (hu : en u = 1) (h : InS ((Cyclo3.cyc3 LibInt.intR).mul u z)) : W36 z = (Cyclo3.cyc3 LibInt.intR).mul u z := by
  unfold W36
  by_cases c1 : InS z
  · rw [ite_pos' _ _ c1]
    exact (same_assoc z u (Cyclo3.cyc3 LibInt.intR).one hu rfl h (by rw [(Cyclo3.cyc3 LibInt.intR).one_mul]; exact c1)).symm.trans ((Cyclo3.cyc3 LibInt.intR).one_mul z) |>.symm
  rw [ite_neg' _ _ c1]
  by_cases c2 : InS ((Cyclo3.cyc3 LibInt.intR).mul (0, 1) z)
  · rw [ite_pos' _ _ c2]; exact same_assoc z u _ hu rfl h c2
  rw [ite_neg' _ _ c2]
  by_cases c3 : InS ((Cyclo3.cyc3 LibInt.intR).mul (-1, -1) z)
  · rw [ite_pos' _ _ c3]; exact same_assoc z u _ hu rfl h c3
  rw [ite_neg' _ _ c3]
  by_cases c4 : InS ((Cyclo3.cyc3 LibInt.intR).mul (-1, 0) z)
  · rw [ite_pos' _ _ c4]; exact same_assoc z u _ hu rfl h c4
  rw [ite_neg' _ _ c4]
  by_cases c5 : InS ((Cyclo3.cyc3 LibInt.intR).mul (0, -1) z)
  · rw [ite_pos' _ _ c5]; exact same_assoc z u _ hu rfl h c5
  rw [ite_neg' _ _ c5]
  by_cases c6 : InS ((Cyclo3.cyc3 LibInt.intR).mul (1, 1) z)
  · rw [ite_pos' _ _ c6]; exact same_assoc z u _ hu rfl h c6
  exfalso
  rcases unit_list u hu with e | e | e | e | e | e <;> rw [e] at h
  · exact c1 (by rw [← (Cyclo3.cyc3 LibInt.intR).one_mul z]; exact h)
  · exact c4 h
  · exact c2 h
  · exact c5 h
  · exact c6 h
  · exact c3 h

theorem w36_zero (z : Int × Int) (h : ∀ u, en u = 1 → ¬ InS ((Cyclo3.cyc3 LibInt.intR).mul u z)) : W36 z = (Cyclo3.cyc3 LibInt.intR).zero := by
  unfold W36
  rw [ite_neg' _ _ (fun c => h (Cyclo3.cyc3 LibInt.intR).one rfl (by rw [(Cyclo3.cyc3 LibInt.intR).one_mul]; exact c)), ite_neg' _ _ (h _ rfl), ite_neg' _ _ (h _ rfl),
    ite_neg' _ _ (h _ rfl), ite_neg' _ _ (h _ rfl), ite_neg' _ _ (h _ rfl)]

theorem odd_factor (x y K : Int) (h : x * y = 2 * K + 1) : ∃ k, x = 2 * k + 1 := by
  rcases GaussInt.int_even_odd x with ⟨c, hc⟩ | hc
  · exfalso; exact GaussInt.int_odd_ne_even K (c * y) (by rw [← h, hc]; lib_int)
  · exact hc

theorem c3_factor (x y : Int) (h : C3 (x * y)) : C3 x := by
  obtain ⟨q, hq | hq | hq⟩ := res3 x
  · exact (c3_ne _ (q * y) h (by rw [hq]; lib_int)).elim
  · exact ⟨q, Or.inl hq⟩
  · exact ⟨q + -1, Or.inr (by rw [hq]; lib_int)⟩

theorem w36_cases (z : Int × Int) : (∃ u, en u = 1 ∧ InS ((Cyclo3.cyc3 LibInt.intR).mul u z)) ∨ (∀ u, en u = 1 → ¬ InS ((Cyclo3.cyc3 LibInt.intR).mul u z)) := by
  by_cases c1 : InS z
  · exact Or.inl ⟨(Cyclo3.cyc3 LibInt.intR).one, rfl, by rw [(Cyclo3.cyc3 LibInt.intR).one_mul]; exact c1⟩
  by_cases c2 : InS ((Cyclo3.cyc3 LibInt.intR).mul (0, 1) z)
  · exact Or.inl ⟨(0, 1), rfl, c2⟩
  by_cases c3 : InS ((Cyclo3.cyc3 LibInt.intR).mul (-1, -1) z)
  · exact Or.inl ⟨(-1, -1), rfl, c3⟩
  by_cases c4 : InS ((Cyclo3.cyc3 LibInt.intR).mul (-1, 0) z)
  · exact Or.inl ⟨(-1, 0), rfl, c4⟩
  by_cases c5 : InS ((Cyclo3.cyc3 LibInt.intR).mul (0, -1) z)
  · exact Or.inl ⟨(0, -1), rfl, c5⟩
  by_cases c6 : InS ((Cyclo3.cyc3 LibInt.intR).mul (1, 1) z)
  · exact Or.inl ⟨(1, 1), rfl, c6⟩
  refine Or.inr (fun u hu h => ?_)
  rcases unit_list u hu with e | e | e | e | e | e <;> rw [e] at h
  · exact c1 (by rw [← (Cyclo3.cyc3 LibInt.intR).one_mul z]; exact h)
  · exact c4 h
  · exact c2 h
  · exact c5 h
  · exact c6 h
  · exact c3 h

/-- **W36 is multiplicative.** -/
theorem w36_mul (α β : Int × Int) : W36 ((Cyclo3.cyc3 LibInt.intR).mul α β) = (Cyclo3.cyc3 LibInt.intR).mul (W36 α) (W36 β) := by
  rcases w36_cases α with hα | hα
  · rcases w36_cases β with hβ | hβ
    · obtain ⟨u, hu, iu⟩ := hα
      obtain ⟨v, hv, iv⟩ := hβ
      rw [w36_eq α u hu iu, w36_eq β v hv iv]
      have e : (Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul u v) ((Cyclo3.cyc3 LibInt.intR).mul α β) = (Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul u α) ((Cyclo3.cyc3 LibInt.intR).mul v β) := by lib_ring
      rw [w36_eq _ ((Cyclo3.cyc3 LibInt.intR).mul u v) (by rw [en_mul, hu, hv]; rfl) (by rw [e]; exact ins_mul _ _ iu iv), e]
    · rw [w36_zero β hβ]
      rw [w36_zero _ (fun w hw iw => by
        obtain ⟨⟨K, hK⟩, hc⟩ := ins_norm _ iw
        rw [en_mul, hw, en_mul] at hK hc
        rw [show (1 : Int) * (en α * en β) = en β * en α by lib_int] at hK hc
        obtain ⟨v, hv, iv⟩ := ins_exists β (odd_factor _ _ K hK) (c3_factor _ _ hc)
        exact hβ v hv iv)]
      lib_ring
  · rw [w36_zero α hα]
    rw [w36_zero _ (fun w hw iw => by
      obtain ⟨⟨K, hK⟩, hc⟩ := ins_norm _ iw
      rw [en_mul, hw, en_mul] at hK hc
      rw [show (1 : Int) * (en α * en β) = en α * en β by lib_int] at hK hc
      obtain ⟨u, hu, iu⟩ := ins_exists α (odd_factor _ _ K hK) (c3_factor _ _ hc)
      exact hα u hu iu)]
    lib_ring

end W36Mul

#print axioms W36Mul.two_cancel_int
#print axioms W36Mul.abs_one
#print axioms W36Mul.nat_sq_le1
#print axioms W36Mul.nat_sq_one
#print axioms W36Mul.unit_list
#print axioms W36Mul.ins_iff
#print axioms W36Mul.mul1
#print axioms W36Mul.mul2
#print axioms W36Mul.ins_mul
#print axioms W36Mul.no3m
#print axioms W36Mul.ins_unique
#print axioms W36Mul.ins_norm
#print axioms W36Mul.ins_exists
#print axioms W36Mul.same_assoc
#print axioms W36Mul.w36_eq
#print axioms W36Mul.w36_zero
#print axioms W36Mul.odd_factor
#print axioms W36Mul.c3_factor
#print axioms W36Mul.w36_cases
#print axioms W36Mul.w36_mul
