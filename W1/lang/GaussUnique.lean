/-
  lang/GaussUnique — G3 (T43): primary normalisation and uniqueness of the primary splitting in ℤ[i].

  For pairs z = (a, b) (Cyclo4.cyc4 ℤ), Prim z means a + bi primary (GaussInt.Primary: 2 | b, 4 | a + b − 1).
    normalize       N(α) odd ⇒ uα primary for some unit u                       (a odd: ±α;  b odd: ±iα)
    prim_quot       N(xy) odd, x and xy primary ⇒ y primary                        (GaussCube.unit_primary)
    uniq_split      αβ = α'β', all primary, N(α) = N(α') = m, N(β) = N(β') = n, sm + tn = 1 ⇒ α = α', β = β'
    prim_split      γ primary, N(γ) = mn, sm + tn = 1 ⇒ γ = αβ, α, β primary with N(α) = m, N(β) = n
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import W1.lang.GaussCoprime
import W1.lang.GaussCube

namespace GaussUnique

open FTAChain DetChain LibInt GaussEuclid GaussCoprime GaussInt GaussFactor LibGcd

def toGI (z : Int × Int) : GI := ⟨z.1, z.2⟩
def Prim (z : Int × Int) : Prop := Primary (toGI z)

theorem toGI_mul (x y : Int × Int) : toGI ((Cyclo4.cyc4 LibInt.intR).mul x y) = gmul (toGI x) (toGI y) := by
  apply gi_ext
  · show x.1 * y.1 + -(x.2 * y.2) = x.1 * y.1 - x.2 * y.2; lib_int
  · show x.1 * y.2 + x.2 * y.1 = x.1 * y.2 + x.2 * y.1; rfl

theorem gnorm_toGI (z : Int × Int) : gnorm (toGI z) = gn z := rfl

def IsUnitP (u : Int × Int) : Prop := IsUnit (toGI u)

/-- odd x is 4e + 1 or 4e + 3. -/
theorem odd4 (w : Int) : (∃ e, 2 * w + 1 = 4 * e + 1) ∨ (∃ e, 2 * w + 1 = 4 * e + 3) := by
  match int_even_odd w with
  | Or.inl ⟨e, he⟩ => exact Or.inl ⟨e, by rw [he]; lib_int⟩
  | Or.inr ⟨e, he⟩ => exact Or.inr ⟨e, by rw [he]; lib_int⟩

/-- a odd, b even: (a, b) or (−a, −b) is primary. -/
theorem norm_ab (a b w c : Int) (ha : a = 2 * w + 1) (hb : b = 2 * c) : Prim (a, b) ∨ Prim (-a, -b) := by
  match odd4 (w + c) with
  | Or.inl ⟨e, he⟩ => exact Or.inl ⟨⟨c, hb⟩, ⟨e, by show a + b - 1 = 4 * e; rw [ha, hb, show 2 * w + 1 + 2 * c - 1 = (2 * (w + c) + 1) - 1 by lib_int, he]; lib_int⟩⟩
  | Or.inr ⟨e, he⟩ => exact Or.inr ⟨⟨-c, by show -b = 2 * -c; rw [hb]; lib_int⟩, ⟨-e - 1, by
      show -a + -b - 1 = 4 * (-e - 1); rw [ha, hb, show -(2 * w + 1) + -(2 * c) - 1 = -((2 * (w + c) + 1)) - 1 by lib_int, he]; lib_int⟩⟩

theorem parity_cases (a b : Int) (k : Int) (h : a * a + b * b = 2 * k + 1) :
    (∃ w c, a = 2 * w + 1 ∧ b = 2 * c) ∨ (∃ w c, b = 2 * w + 1 ∧ a = 2 * c) := by
  match int_even_odd a, int_even_odd b with
  | Or.inr ⟨w, hw⟩, Or.inl ⟨c, hc⟩ => exact Or.inl ⟨w, c, hw, hc⟩
  | Or.inl ⟨c, hc⟩, Or.inr ⟨w, hw⟩ => exact Or.inr ⟨w, c, hw, hc⟩
  | Or.inl ⟨c, hc⟩, Or.inl ⟨d, hd⟩ =>
    exfalso; exact int_odd_ne_even k (2 * c * c + 2 * d * d) (by rw [← h, hc, hd]; lib_int)
  | Or.inr ⟨w, hw⟩, Or.inr ⟨v, hv⟩ =>
    exfalso; exact int_odd_ne_even k (2 * w * w + 2 * w + 2 * v * v + 2 * v + 1) (by rw [← h, hw, hv]; lib_int)

/-- **Primary normalisation.** -/
theorem normalize (α : Int × Int) (k : Int) (h : gn α = 2 * k + 1) : ∃ u, IsUnitP u ∧ Prim ((Cyclo4.cyc4 LibInt.intR).mul u α) := by
  cases parity_cases α.1 α.2 k h with
  | inl hab =>
    match hab with
    | ⟨w, c, hw, hc⟩ =>
      cases norm_ab α.1 α.2 w c hw hc with
      | inl hp => exact ⟨(1, 0), Or.inl rfl, by rw [show (Cyclo4.cyc4 LibInt.intR).mul (1, 0) α = (α.1, α.2) from (Cyclo4.cyc4 LibInt.intR).one_mul α]; exact hp⟩
      | inr hp => exact ⟨(-1, 0), Or.inr (Or.inl rfl), by
          rw [show (Cyclo4.cyc4 LibInt.intR).mul (-1, 0) α = (-α.1, -α.2) from Prod.ext (by show -1 * α.1 + -(0 * α.2) = -α.1; lib_int) (by show -1 * α.2 + 0 * α.1 = -α.2; lib_int)]; exact hp⟩
  | inr hab =>
    match hab with
    | ⟨w, c, hw, hc⟩ =>
      have hb : -α.2 = 2 * (-w - 1) + 1 := by rw [hw]; lib_int
      cases norm_ab (-α.2) α.1 (-w - 1) c hb hc with
      | inl hp => exact ⟨(0, 1), Or.inr (Or.inr (Or.inl rfl)), by
          rw [show (Cyclo4.cyc4 LibInt.intR).mul (0, 1) α = (-α.2, α.1) from Prod.ext (by show 0 * α.1 + -(1 * α.2) = -α.2; lib_int) (by show 0 * α.2 + 1 * α.1 = α.1; lib_int)]; exact hp⟩
      | inr hp => exact ⟨(0, -1), Or.inr (Or.inr (Or.inr rfl)), by
          rw [show (Cyclo4.cyc4 LibInt.intR).mul (0, -1) α = (- -α.2, -α.1) from Prod.ext (by show 0 * α.1 + -(-1 * α.2) = - -α.2; lib_int) (by show 0 * α.2 + -1 * α.1 = -α.1; lib_int)]; exact hp⟩

theorem toGI_inj (x y : Int × Int) (h : toGI x = toGI y) : x = y :=
  Prod.ext (congrArg GI.re h) (congrArg GI.im h)

theorem unit_gn (u : Int × Int) (hu : IsUnitP u) : gn u = 1 ∧ (Cyclo4.cyc4 LibInt.intR).mul u (cj u) = (Cyclo4.cyc4 LibInt.intR).one := by
  have hu' : u = (u.1, u.2) := rfl
  rcases hu with h | h | h | h <;>
  · have e := toGI_inj u _ (h.trans (show _ = toGI (_ , _) from rfl))
    rw [e]; exact ⟨rfl, rfl⟩

theorem prim_mulP (x y : Int × Int) (hx : Prim x) (hy : Prim y) : Prim ((Cyclo4.cyc4 LibInt.intR).mul x y) := by
  unfold Prim; rw [toGI_mul]; exact prim_mul _ _ hx hy

/-- y is primary when x and xy are (N(y) odd). -/
theorem prim_quot (x y : Int × Int) (k : Int) (hk : gn y = 2 * k + 1) (hx : Prim x) (hxy : Prim ((Cyclo4.cyc4 LibInt.intR).mul x y)) : Prim y := by
  match normalize y k hk with
  | ⟨u, hu, hpu⟩ =>
    have h1 : Prim ((Cyclo4.cyc4 LibInt.intR).mul u ((Cyclo4.cyc4 LibInt.intR).mul x y)) := by
      rw [show (Cyclo4.cyc4 LibInt.intR).mul u ((Cyclo4.cyc4 LibInt.intR).mul x y) = (Cyclo4.cyc4 LibInt.intR).mul x ((Cyclo4.cyc4 LibInt.intR).mul u y) by lib_ring]; exact prim_mulP _ _ hx hpu
    have h2 : Primary (gmul (toGI u) (toGI ((Cyclo4.cyc4 LibInt.intR).mul x y))) := by rw [← toGI_mul]; exact h1
    have hu1 := GaussCube.unit_primary _ _ hu hxy h2
    have : u = (Cyclo4.cyc4 LibInt.intR).one := toGI_inj u (Cyclo4.cyc4 LibInt.intR).one hu1
    rw [this, (Cyclo4.cyc4 LibInt.intR).one_mul] at hpu
    exact hpu

/-- **Uniqueness of the primary splitting.** -/
theorem uniq_split (α β α' β' : Int × Int) (M N s t : Int) (hα : gn α = M) (hα' : gn α' = M) (hβ' : gn β' = N)
    (hst : s * M + t * N = 1) (hM : M ≠ 0) (pα : Prim α) (pα' : Prim α') (h : (Cyclo4.cyc4 LibInt.intR).mul α β = (Cyclo4.cyc4 LibInt.intR).mul α' β') :
    α = α' ∧ β = β' := by
  have hco : (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (emb s) (cj α)) α) ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (emb t) (cj β')) β') = (Cyclo4.cyc4 LibInt.intR).one := by
    rw [show (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (emb s) (cj α)) α) ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (emb t) (cj β')) β') = (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (emb s) ((Cyclo4.cyc4 LibInt.intR).mul α (cj α))) ((Cyclo4.cyc4 LibInt.intR).mul (emb t) ((Cyclo4.cyc4 LibInt.intR).mul β' (cj β'))) by lib_ring,
      mul_cj, mul_cj, hα, hβ']
    show (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (emb s) (emb M)) ((Cyclo4.cyc4 LibInt.intR).mul (emb t) (emb N)) = _
    rw [emb_mul, emb_mul, ← emb_add, hst]; rfl
  match euclid_coprime α β' α' _ _ hco ⟨β, by rw [show (Cyclo4.cyc4 LibInt.intR).mul β' α' = (Cyclo4.cyc4 LibInt.intR).mul α' β' by lib_ring, ← h]⟩ with
  | ⟨w, hw⟩ =>
    have hgw : gn w = 1 := by
      have e : M * gn w = M * 1 := by
        calc M * gn w = gn α * gn w := by rw [hα]
          _ = gn α' := by rw [← GaussEuclid.norm_mul, ← hw]
          _ = M * 1 := by rw [hα']; lib_int
      have e0 : M * (gn w + -1) = 0 := by rw [show M * (gn w + -1) = M * gn w + -(M * 1) by lib_int, e]; lib_int
      cases int_noZD _ _ e0 with
      | inl h0 => exact absurd h0 hM
      | inr h0 => calc gn w = (gn w + -1) + 1 := by lib_int
          _ = 1 := by rw [h0]; rfl
    have hu : IsUnit (toGI w) := norm_one _ hgw
    have h2 : Primary (gmul (toGI w) (toGI α)) := by
      rw [← toGI_mul, show (Cyclo4.cyc4 LibInt.intR).mul w α = α' by rw [hw]; lib_ring]; exact pα'
    have hw1 : w = (Cyclo4.cyc4 LibInt.intR).one := toGI_inj w (Cyclo4.cyc4 LibInt.intR).one (GaussCube.unit_primary _ _ hu pα h2)
    have hαα : α = α' := by rw [hw, hw1]; lib_ring
    refine ⟨hαα, ?_⟩
    have h0 : (Cyclo4.cyc4 LibInt.intR).mul α ((Cyclo4.cyc4 LibInt.intR).add β ((Cyclo4.cyc4 LibInt.intR).neg β')) = (Cyclo4.cyc4 LibInt.intR).zero := by
      rw [show (Cyclo4.cyc4 LibInt.intR).mul α ((Cyclo4.cyc4 LibInt.intR).add β ((Cyclo4.cyc4 LibInt.intR).neg β')) = (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul α β) ((Cyclo4.cyc4 LibInt.intR).neg ((Cyclo4.cyc4 LibInt.intR).mul α β')) by lib_ring, h, ← hαα]; lib_ring
    have := cancel_left α _ (by rw [hα]; exact hM) h0
    calc β = (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add β ((Cyclo4.cyc4 LibInt.intR).neg β')) β' := by lib_ring
      _ = β' := by rw [this]; lib_ring

/-- **Existence of the primary splitting.** -/
theorem prim_split (γ : Int × Int) (m n : Nat) (s t km kn : Int) (hγ : gn γ = Int.ofNat ((m + 1) * (n + 1)))
    (hst : s * Int.ofNat (m + 1) + t * Int.ofNat (n + 1) = 1) (hm : Int.ofNat (m + 1) = 2 * km + 1) (hn : Int.ofNat (n + 1) = 2 * kn + 1)
    (pγ : Prim γ) : ∃ α β, γ = (Cyclo4.cyc4 LibInt.intR).mul α β ∧ Prim α ∧ Prim β ∧ gn α = Int.ofNat (m + 1) ∧ gn β = Int.ofNat (n + 1) := by
  match coprime_split γ m n s t hγ hst with
  | ⟨α0, β0, h0, hα0, hβ0⟩ =>
    match normalize α0 km (by rw [hα0, hm]) with
    | ⟨u, hu, pu⟩ =>
      have ⟨gu, uc⟩ := unit_gn u hu
      have hβn : gn ((Cyclo4.cyc4 LibInt.intR).mul (cj u) β0) = Int.ofNat (n + 1) := by
        rw [GaussEuclid.norm_mul, show gn (cj u) = gn u from gn_cj u, gu, hβ0]; lib_int
      have hsplit : γ = (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul u α0) ((Cyclo4.cyc4 LibInt.intR).mul (cj u) β0) := by
        rw [h0, show (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul u α0) ((Cyclo4.cyc4 LibInt.intR).mul (cj u) β0) = (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul u (cj u)) ((Cyclo4.cyc4 LibInt.intR).mul α0 β0) by lib_ring, uc]; lib_ring
      refine ⟨(Cyclo4.cyc4 LibInt.intR).mul u α0, (Cyclo4.cyc4 LibInt.intR).mul (cj u) β0, hsplit, pu,
        prim_quot _ _ kn (by rw [hβn, hn]) pu (by rw [← hsplit]; exact pγ),
        by rw [GaussEuclid.norm_mul, gu, hα0]; lib_int, hβn⟩

end GaussUnique

#print axioms GaussUnique.toGI_mul
#print axioms GaussUnique.odd4
#print axioms GaussUnique.norm_ab
#print axioms GaussUnique.parity_cases
#print axioms GaussUnique.normalize
#print axioms GaussUnique.toGI_inj
#print axioms GaussUnique.unit_gn
#print axioms GaussUnique.prim_mulP
#print axioms GaussUnique.prim_quot
#print axioms GaussUnique.uniq_split
#print axioms GaussUnique.prim_split
