/-
  lang/EisUnique3 — T50, cycle 614: uniqueness and existence of the primary splitting in ℤ[ω].

    unit_one3     N(u) = 1, α and uα ≡ 1 (mod 3) ⇒ u = 1      (u ≡ 1 mod 3 via u·N(α) = (uα)ᾱ; then T = Tr u = 2 − 9N(w) for
                                                            u = 1 + 3w, and T² ≤ 4N(u) = 4 forces N(w) = 0)
    prim3_quot    x, xy ≡ 1 (mod 3), 3 ∤ N(y) ⇒ y ≡ 1 (mod 3)
    uniq_split3   αβ = α'β', α, α' ≡ 1 (mod 3), N(α) = N(α') = M, N(β') = N, sM + tN = 1 ⇒ α = α', β = β'
    prim3_split   γ ≡ 1 (mod 3), N(γ) = mn coprime, 3 ∤ m, n ⇒ γ = αβ, α, β ≡ 1 (mod 3), N(α) = m, N(β) = n
  The ℤ[ω] analogue of GaussUnique (with EisCoprime, EisPrim).
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import W1.lang.EisPrim

namespace EisUnique3

open FTAChain DetChain LibInt EisEuclid EisPrim

theorem big81 (c : Nat) (T : Nat) (hT : T ≤ 4) (h : T + 36 * (c + 1) = 4 + 81 * ((c + 1) * (c + 1))) : False := by
  have h1 : T + 36 * (c + 1) ≤ 4 + 36 * (c + 1) := Nat.add_le_add_right hT _
  have h2 : 4 + 81 * ((c + 1) * (c + 1)) = (4 + 36 * (c + 1)) + (45 + (81 * (c * c) + 126 * c)) := by lib_nat
  rw [h, h2] at h1
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 44) (Nat.le_add_right 45 _))) h1)

/-- a unit ≡ 1 (mod 3) is 1. -/
theorem unit_three (w1 w2 : Int) (hu : en (3 * w1 + 1, 3 * w2) = 1) : w1 = 0 ∧ w2 = 0 := by
  obtain ⟨c, hc, _⟩ := en_rep (w1, w2)
  have hT : (2 * (3 * w1 + 1) + -(3 * w2)) = 2 + -(9 * Int.ofNat c) := by
    rw [← hc]
    have e1 : en (3 * w1 + 1, 3 * w2) = 1 + (6 * w1 + -(3 * w2)) + 9 * en (w1, w2) := by
      show (3 * w1 + 1) * (3 * w1 + 1) + -((3 * w1 + 1) * (3 * w2)) + 3 * w2 * (3 * w2) = 1 + (6 * w1 + -(3 * w2)) + 9 * (w1 * w1 + -(w1 * w2) + w2 * w2)
      lib_int
    rw [hu] at e1
    calc (2 * (3 * w1 + 1) + -(3 * w2)) = 2 + (6 * w1 + -(3 * w2)) := by lib_int
      _ = 2 + ((1 + (6 * w1 + -(3 * w2)) + 9 * en (w1, w2)) + -(1 + 9 * en (w1, w2))) := by lib_int
      _ = 2 + -(9 * en (w1, w2)) := by rw [← e1]; lib_int
  have h4 : Int.ofNat (Int.natAbs (2 * (3 * w1 + 1) + -(3 * w2)) * Int.natAbs (2 * (3 * w1 + 1) + -(3 * w2)) + 3 * (Int.natAbs (3 * w2) * Int.natAbs (3 * w2))) = Int.ofNat 4 := by
    show Int.ofNat (Int.natAbs (2 * (3 * w1 + 1) + -(3 * w2)) * Int.natAbs (2 * (3 * w1 + 1) + -(3 * w2))) + 3 * Int.ofNat (Int.natAbs (3 * w2) * Int.natAbs (3 * w2)) = _
    rw [GaussEuclid.nas, GaussEuclid.nas]
    calc _ = 4 * en (3 * w1 + 1, 3 * w2) := by
          show _ = 4 * ((3 * w1 + 1) * (3 * w1 + 1) + -((3 * w1 + 1) * (3 * w2)) + 3 * w2 * (3 * w2))
          lib_int
      _ = Int.ofNat 4 := by rw [hu]; rfl
  have hle : Int.natAbs (2 * (3 * w1 + 1) + -(3 * w2)) * Int.natAbs (2 * (3 * w1 + 1) + -(3 * w2)) ≤ 4 := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq (Int.ofNat.inj h4))
  have hsq : Int.ofNat (Int.natAbs (2 * (3 * w1 + 1) + -(3 * w2)) * Int.natAbs (2 * (3 * w1 + 1) + -(3 * w2)) + 36 * c) = Int.ofNat (4 + 81 * (c * c)) := by
    show Int.ofNat (Int.natAbs (2 * (3 * w1 + 1) + -(3 * w2)) * Int.natAbs (2 * (3 * w1 + 1) + -(3 * w2))) + Int.ofNat 36 * Int.ofNat c = Int.ofNat 4 + Int.ofNat 81 * (Int.ofNat c * Int.ofNat c)
    rw [GaussEuclid.nas, hT]
    show (2 + -(9 * Int.ofNat c)) * (2 + -(9 * Int.ofNat c)) + 36 * Int.ofNat c = 4 + 81 * (Int.ofNat c * Int.ofNat c)
    lib_int
  cases c with
  | succ c => exact (big81 c _ hle (Int.ofNat.inj hsq)).elim
  | zero =>
    have hz := nrm_zero (w1, w2) (by unfold nrm; rw [hc]; rfl)
    exact ⟨congrArg Prod.fst hz, congrArg Prod.snd hz⟩

/-- **N(u) = 1 and α, uα ≡ 1 (mod 3) ⇒ u = 1.** -/
theorem unit_one3 (u α : Int × Int) (hu : en u = 1) (pα : Prim3 α) (pu : Prim3 ((Cyclo3.cyc3 LibInt.intR).mul u α)) :
    u = (Cyclo3.cyc3 LibInt.intR).one := by
  obtain ⟨u1, u2⟩ := u
  obtain ⟨a, b⟩ := α
  obtain ⟨e, f, ha, hb⟩ := pα
  obtain ⟨g, h, hg, hh⟩ := pu
  have hg' : u1 * a + -(u2 * b) = 3 * g + 1 := hg
  have hh' : u1 * b + u2 * a + -(u2 * b) = 3 * h := hh
  have ha' : a = 3 * e + 1 := ha
  have hb' : b = 3 * f := hb
  have k1 : u1 * (a * a + -(a * b) + b * b) = (u1 * a + -(u2 * b)) * (a + -b) + (u1 * b + u2 * a + -(u2 * b)) * b := by lib_int
  have k2 : u2 * (a * a + -(a * b) + b * b) = (u1 * b + u2 * a + -(u2 * b)) * a + -((u1 * a + -(u2 * b)) * b) := by lib_int
  rw [hg', hh'] at k1 k2
  rw [ha', hb'] at k1 k2
  generalize hK : 3 * e * e + 2 * e + -(3 * e * f) + -f + 3 * f * f = K
  have hN : (3 * e + 1) * (3 * e + 1) + -((3 * e + 1) * (3 * f)) + 3 * f * (3 * f) = 3 * K + 1 := by rw [← hK]; lib_int
  rw [hN] at k1 k2
  have hu1 : u1 = 3 * ((3 * g + 1) * (e + -f) + g + 3 * h * f + -(K * u1)) + 1 := by
    calc u1 = u1 * (3 * K + 1) + -(3 * (K * u1)) := by lib_int
      _ = _ := by rw [k1]; lib_int
  have hu2 : u2 = 3 * (h * (3 * e + 1) + -((3 * g + 1) * f) + -(K * u2)) := by
    calc u2 = u2 * (3 * K + 1) + -(3 * (K * u2)) := by lib_int
      _ = _ := by rw [k2]; lib_int
  have hu' : en (3 * ((3 * g + 1) * (e + -f) + g + 3 * h * f + -(K * u1)) + 1, 3 * (h * (3 * e + 1) + -((3 * g + 1) * f) + -(K * u2))) = 1 := by
    rw [← hu1, ← hu2]; exact hu
  obtain ⟨z1, z2⟩ := unit_three _ _ hu'
  apply Prod.ext
  · show u1 = 1; rw [hu1, z1]; rfl
  · show u2 = 0; rw [hu2, z2]; rfl

/-- y ≡ 1 (mod 3) when x and xy are (3 ∤ N(y)). -/
theorem prim3_quot (x y : Int × Int) (hy : C3 (en y)) (hx : Prim3 x) (hxy : Prim3 ((Cyclo3.cyc3 LibInt.intR).mul x y)) : Prim3 y := by
  obtain ⟨u, hu, hpu⟩ := normalize3 y hy
  have h1 : Prim3 ((Cyclo3.cyc3 LibInt.intR).mul u ((Cyclo3.cyc3 LibInt.intR).mul x y)) := by
    rw [show (Cyclo3.cyc3 LibInt.intR).mul u ((Cyclo3.cyc3 LibInt.intR).mul x y) = (Cyclo3.cyc3 LibInt.intR).mul x ((Cyclo3.cyc3 LibInt.intR).mul u y) by lib_ring]
    exact prim3_mul _ _ hx hpu
  have hu1 := unit_one3 u _ hu hxy h1
  rw [hu1, (Cyclo3.cyc3 LibInt.intR).one_mul] at hpu
  exact hpu

/-- **Uniqueness of the primary splitting.** -/
theorem uniq_split3 (α β α' β' : Int × Int) (M N s t : Int) (hα : en α = M) (hα' : en α' = M) (hβ' : en β' = N)
    (hst : s * M + t * N = 1) (hM : M ≠ 0) (pα : Prim3 α) (pα' : Prim3 α') (h : (Cyclo3.cyc3 LibInt.intR).mul α β = (Cyclo3.cyc3 LibInt.intR).mul α' β') :
    α = α' ∧ β = β' := by
  have hco : (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul (EisCoprime.emb s) (cj α)) α) ((Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul (EisCoprime.emb t) (cj β')) β') = (Cyclo3.cyc3 LibInt.intR).one := by
    rw [show (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul (EisCoprime.emb s) (cj α)) α) ((Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul (EisCoprime.emb t) (cj β')) β') = (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul (EisCoprime.emb s) ((Cyclo3.cyc3 LibInt.intR).mul α (cj α))) ((Cyclo3.cyc3 LibInt.intR).mul (EisCoprime.emb t) ((Cyclo3.cyc3 LibInt.intR).mul β' (cj β'))) by lib_ring,
      mul_cj, mul_cj, hα, hβ']
    show (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul (EisCoprime.emb s) (EisCoprime.emb M)) ((Cyclo3.cyc3 LibInt.intR).mul (EisCoprime.emb t) (EisCoprime.emb N)) = _
    rw [EisCoprime.emb_mul, EisCoprime.emb_mul, ← EisCoprime.emb_add, hst]; rfl
  match eeuclid α β' α' _ _ hco ⟨β, by rw [show (Cyclo3.cyc3 LibInt.intR).mul β' α' = (Cyclo3.cyc3 LibInt.intR).mul α' β' by lib_ring, ← h]⟩ with
  | ⟨w, hw⟩ =>
    have hgw : en w = 1 := by
      have e : M * en w = M * 1 := by
        calc M * en w = en α * en w := by rw [hα]
          _ = en α' := by rw [← en_mul, ← hw]
          _ = M * 1 := by rw [hα']; lib_int
      have e0 : M * (en w + -1) = 0 := by rw [show M * (en w + -1) = M * en w + -(M * 1) by lib_int, e]; lib_int
      cases int_noZD _ _ e0 with
      | inl h0 => exact absurd h0 hM
      | inr h0 => calc en w = (en w + -1) + 1 := by lib_int
          _ = 1 := by rw [h0]; rfl
    have hw1 : w = (Cyclo3.cyc3 LibInt.intR).one :=
      unit_one3 w α hgw pα (by rw [show (Cyclo3.cyc3 LibInt.intR).mul w α = α' by rw [hw]; lib_ring]; exact pα')
    have hαα : α = α' := by rw [hw, hw1]; lib_ring
    refine ⟨hαα, ?_⟩
    have h0 : (Cyclo3.cyc3 LibInt.intR).mul α ((Cyclo3.cyc3 LibInt.intR).add β ((Cyclo3.cyc3 LibInt.intR).neg β')) = (Cyclo3.cyc3 LibInt.intR).zero := by
      rw [show (Cyclo3.cyc3 LibInt.intR).mul α ((Cyclo3.cyc3 LibInt.intR).add β ((Cyclo3.cyc3 LibInt.intR).neg β')) = (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul α β) ((Cyclo3.cyc3 LibInt.intR).neg ((Cyclo3.cyc3 LibInt.intR).mul α β')) by lib_ring, h, ← hαα]; lib_ring
    have := EisCoprime.cancel_left α _ (by rw [hα]; exact hM) h0
    calc β = (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add β ((Cyclo3.cyc3 LibInt.intR).neg β')) β' := by lib_ring
      _ = β' := by rw [this]; lib_ring

/-- **Existence of the primary splitting.** -/
theorem prim3_split (γ : Int × Int) (m n : Nat) (s t : Int) (hγ : en γ = Int.ofNat ((m + 1) * (n + 1)))
    (hst : s * Int.ofNat (m + 1) + t * Int.ofNat (n + 1) = 1) (hm : C3 (Int.ofNat (m + 1))) (hn : C3 (Int.ofNat (n + 1)))
    (pγ : Prim3 γ) : ∃ α β, γ = (Cyclo3.cyc3 LibInt.intR).mul α β ∧ Prim3 α ∧ Prim3 β ∧ en α = Int.ofNat (m + 1) ∧ en β = Int.ofNat (n + 1) := by
  match EisCoprime.ecoprime_split γ m n s t hγ hst with
  | ⟨α0, β0, h0, hα0, hβ0⟩ =>
    match normalize3 α0 (by rw [hα0]; exact hm) with
    | ⟨u, gu, pu⟩ =>
      have uc : (Cyclo3.cyc3 LibInt.intR).mul u (cj u) = (Cyclo3.cyc3 LibInt.intR).one := by rw [mul_cj, gu]; rfl
      have hβn : en ((Cyclo3.cyc3 LibInt.intR).mul (cj u) β0) = Int.ofNat (n + 1) := by
        rw [en_mul, show en (cj u) = en u from en_cj u, gu, hβ0]; lib_int
      have hsplit : γ = (Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul u α0) ((Cyclo3.cyc3 LibInt.intR).mul (cj u) β0) := by
        rw [h0, show (Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul u α0) ((Cyclo3.cyc3 LibInt.intR).mul (cj u) β0) = (Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul u (cj u)) ((Cyclo3.cyc3 LibInt.intR).mul α0 β0) by lib_ring, uc]; lib_ring
      refine ⟨(Cyclo3.cyc3 LibInt.intR).mul u α0, (Cyclo3.cyc3 LibInt.intR).mul (cj u) β0, hsplit, pu,
        prim3_quot _ _ (by rw [hβn]; exact hn) pu (by rw [← hsplit]; exact pγ),
        by rw [en_mul, gu, hα0]; lib_int, hβn⟩

end EisUnique3

#print axioms EisUnique3.big81
#print axioms EisUnique3.unit_three
#print axioms EisUnique3.unit_one3
#print axioms EisUnique3.prim3_quot
#print axioms EisUnique3.uniq_split3
#print axioms EisUnique3.prim3_split
