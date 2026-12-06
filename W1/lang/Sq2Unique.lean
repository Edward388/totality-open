/-
  lang/Sq2Unique — T48/T50, cycle 628: primary elements of ℤ[√−2] and the unique primary splitting.

  Prim2 z :⇔ (b = 2s, a = 4e + 1 − 2s) ∨ (b = 4f + 1, a odd)    for z = a + b√−2
  (the subgroup ⟨1 + √−2⟩ of (ℤ[√−2]/4)^×, of index 2 and not containing −1):
    prim2_mul     closed under products (explicit witnesses)
    normalize2    N(α) odd ⇒ α or −α is primary
    unit_pm       N(u) = 1 ⇒ u = ±1;   unit_one2   α, uα primary, N(u) = 1 ⇒ u = 1
    prim2_quot, uniq_split2, prim2_split    as in GaussUnique / EisUnique3 (with Sq2Coprime)
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import W1.lang.Sq2Coprime
import W1.lang.GaussUnique
import W1.lang.W36Mul

namespace Sq2Unique

open FTAChain DetChain LibInt Sq2Euclid

def Prim2 (z : Int × Int) : Prop := (∃ s e : Int, z.2 = 2 * s ∧ z.1 = 4 * e + 1 - 2 * s) ∨ (∃ f r : Int, z.2 = 4 * f + 1 ∧ z.1 = 2 * r + 1)

theorem mul1 (x y : Int × Int) : ((Quad.quad LibInt.intR (-2)).mul x y).1 = x.1 * y.1 + -2 * (x.2 * y.2) := rfl
theorem mul2 (x y : Int × Int) : ((Quad.quad LibInt.intR (-2)).mul x y).2 = x.1 * y.2 + x.2 * y.1 := rfl

theorem prim2_AB (a b c d : Int) (s e f r : Int) (hb : b = 2 * s) (ha : a = 4 * e + 1 - 2 * s) (hd : d = 4 * f + 1) (hc : c = 2 * r + 1) :
    Prim2 ((Quad.quad LibInt.intR (-2)).mul (a, b) (c, d)) :=
  Or.inr ⟨e + 4 * e * f + f + -2 * f * s + r * s, 2 * e + 4 * e * r + -8 * f * s + r + -2 * r * s + -3 * s,
    by rw [mul2]; show a * d + b * c = _; rw [ha, hb, hc, hd]; lib_int,
    by rw [mul1]; show a * c + -2 * (b * d) = _; rw [ha, hb, hc, hd]; lib_int⟩

/-- **The primary class is closed under products.** -/
theorem prim2_mul (x y : Int × Int) (hx : Prim2 x) (hy : Prim2 y) : Prim2 ((Quad.quad LibInt.intR (-2)).mul x y) := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  rcases hx with ⟨s, e, hb, ha⟩ | ⟨f, r, hb, ha⟩ <;> rcases hy with ⟨s2, e2, hd, hc⟩ | ⟨f2, r2, hd, hc⟩
  · exact Or.inl ⟨4 * e * s2 + 4 * e2 * s + s + -4 * s * s2 + s2, e + 4 * e * e2 + e2 + -3 * s * s2,
      by rw [mul2]; show a * d + b * c = _; rw [show a = 4 * e + 1 - 2 * s from ha, show b = 2 * s from hb, show c = 4 * e2 + 1 - 2 * s2 from hc, show d = 2 * s2 from hd]; lib_int,
      by rw [mul1]; show a * c + -2 * (b * d) = _; rw [show a = 4 * e + 1 - 2 * s from ha, show b = 2 * s from hb, show c = 4 * e2 + 1 - 2 * s2 from hc, show d = 2 * s2 from hd]; lib_int⟩
  · exact prim2_AB a b c d s e f2 r2 hb ha hd hc
  · rw [(Quad.quad LibInt.intR (-2)).mul_comm]; exact prim2_AB c d a b s2 e2 f r hd hc hb ha
  · exact Or.inl ⟨1 + 2 * f + 4 * f * r2 + 2 * f2 + 4 * f2 * r + r + r2, -f + -8 * f * f2 + 2 * f * r2 + -f2 + 2 * f2 * r + r + r * r2 + r2,
      by rw [mul2]; show a * d + b * c = _; rw [show a = 2 * r + 1 from ha, show b = 4 * f + 1 from hb, show c = 2 * r2 + 1 from hc, show d = 4 * f2 + 1 from hd]; lib_int,
      by rw [mul1]; show a * c + -2 * (b * d) = _; rw [show a = 2 * r + 1 from ha, show b = 4 * f + 1 from hb, show c = 2 * r2 + 1 from hc, show d = 4 * f2 + 1 from hd]; lib_int⟩

theorem neg_mul' (z : Int × Int) : (Quad.quad LibInt.intR (-2)).mul (-1, 0) z = (-z.1, -z.2) :=
  Prod.ext (by show -1 * z.1 + -2 * (0 * z.2) = -z.1; lib_int) (by show -1 * z.2 + 0 * z.1 = -z.2; lib_int)

/-- **Normalisation**: N(α) odd ⇒ α or −α primary. -/
theorem normalize2 (α : Int × Int) (k : Int) (h : en α = 2 * k + 1) : ∃ u, en u = 1 ∧ Prim2 ((Quad.quad LibInt.intR (-2)).mul u α) := by
  obtain ⟨a, b⟩ := α
  have h' : a * a + 2 * (b * b) = 2 * k + 1 := h
  rcases GaussInt.int_even_odd a with ⟨w, hw⟩ | ⟨w, hw⟩
  · exact (GaussInt.int_odd_ne_even k (2 * w * w + b * b) (by rw [← h', hw]; lib_int)).elim
  rcases GaussInt.int_even_odd b with ⟨c, hc⟩ | ⟨c, hc⟩
  · rcases GaussUnique.odd4 (w + c) with ⟨E, hE⟩ | ⟨E, hE⟩
    · exact ⟨(Quad.quad LibInt.intR (-2)).one, rfl, by rw [(Quad.quad LibInt.intR (-2)).one_mul]; exact Or.inl ⟨c, E, hc, by
        calc a = (2 * (w + c) + 1) - 2 * c := by rw [hw]; lib_int
          _ = _ := by rw [hE]⟩⟩
    · refine ⟨(-1, 0), rfl, ?_⟩
      rw [neg_mul']
      exact Or.inl ⟨-c, -E + -1, by show -b = _; rw [hc]; lib_int, by
        show -a = _
        calc -a = -(2 * (w + c) + 1) + 2 * c := by rw [hw]; lib_int
          _ = _ := by rw [hE]; lib_int⟩
  · rcases GaussUnique.odd4 c with ⟨F, hF⟩ | ⟨F, hF⟩
    · exact ⟨(Quad.quad LibInt.intR (-2)).one, rfl, by rw [(Quad.quad LibInt.intR (-2)).one_mul]; exact Or.inr ⟨F, w, by rw [hc, hF], hw⟩⟩
    · refine ⟨(-1, 0), rfl, ?_⟩
      rw [neg_mul']
      exact Or.inr ⟨-F + -1, -w + -1, by show -b = _; rw [hc, hF]; lib_int, by show -a = _; rw [hw]; lib_int⟩

theorem unit_pm (u : Int × Int) (h : en u = 1) : u = (Quad.quad LibInt.intR (-2)).one ∨ u = (-1, 0) := by
  obtain ⟨a, b⟩ := u
  have h' : a * a + 2 * (b * b) = 1 := h
  have hn : Int.natAbs a * Int.natAbs a + 2 * (Int.natAbs b * Int.natAbs b) = 1 := Int.ofNat.inj (by
    show Int.ofNat (Int.natAbs a * Int.natAbs a) + 2 * Int.ofNat (Int.natAbs b * Int.natAbs b) = 1
    rw [GaussEuclid.nas, GaussEuclid.nas, h'])
  have hB : Int.natAbs b * Int.natAbs b = 0 := by
    cases hb : Int.natAbs b * Int.natAbs b with
    | zero => rfl
    | succ t => rw [hb, show Int.natAbs a * Int.natAbs a + 2 * (t + 1) = (Int.natAbs a * Int.natAbs a + 2 * t + 1) + 1 by lib_nat] at hn; exact Nat.noConfusion (Nat.succ.inj hn)
  have b0 : b = 0 := GaussEuclid.natAbs_zero b (by cases nat_mul_zero _ _ hB with | inl e => exact e | inr e => exact e)
  rw [hB] at hn
  rcases W36Mul.abs_one a (W36Mul.nat_sq_one _ hn) with e | e
  · exact Or.inl (by rw [e, b0]; rfl)
  · exact Or.inr (by rw [e, b0])

/-- **A unit taking a primary element to a primary element is 1.** -/
theorem unit_one2 (u α : Int × Int) (hu : en u = 1) (pα : Prim2 α) (pu : Prim2 ((Quad.quad LibInt.intR (-2)).mul u α)) : u = (Quad.quad LibInt.intR (-2)).one := by
  rcases unit_pm u hu with e | e
  · exact e
  exfalso
  rw [e, neg_mul'] at pu
  obtain ⟨a, b⟩ := α
  rcases pα with ⟨s, e1, hb, ha⟩ | ⟨f, r, hb, ha⟩ <;> rcases pu with ⟨s2, e2, hb2, ha2⟩ | ⟨f2, r2, hb2, ha2⟩
  · have hb' : b = 2 * s := hb
    have hs : s2 = -s := W36Mul.two_cancel_int s2 (-s) (by rw [← show -b = 2 * s2 from hb2, hb']; lib_int)
    have ha' : a = 4 * e1 + 1 - 2 * s := ha
    have ha2' : -a = 4 * e2 + 1 - 2 * s2 := ha2
    rw [hs] at ha2'
    have hsum : 2 * (2 * (e1 + e2) + 1) = 2 * 0 := by
      calc 2 * (2 * (e1 + e2) + 1) = (4 * e1 + 1 - 2 * s) + (4 * e2 + 1 - 2 * -s) := by lib_int
        _ = a + -a := by rw [← ha', ← ha2']
        _ = 2 * 0 := by lib_int
    exact GaussInt.int_odd_ne_even (e1 + e2) 0 (W36Mul.two_cancel_int _ _ hsum)
  · have h1 : b = 2 * s := hb
    have h2 : -b = 4 * f2 + 1 := hb2
    exact GaussInt.int_odd_ne_even (2 * f2) (-s) (by
      calc 2 * (2 * f2) + 1 = -b := by rw [h2]; lib_int
        _ = 2 * -s := by rw [h1]; lib_int)
  · have h1 : b = 4 * f + 1 := hb
    have h2 : -b = 2 * s2 := hb2
    exact GaussInt.int_odd_ne_even (2 * f) (-s2) (by
      calc 2 * (2 * f) + 1 = b := by rw [h1]; lib_int
        _ = -(-b) := by lib_int
        _ = 2 * -s2 := by rw [h2]; lib_int)
  · have h1 : b = 4 * f + 1 := hb
    have h2 : -b = 4 * f2 + 1 := hb2
    have hsum : 2 * (2 * (f + f2) + 1) = 2 * 0 := by
      calc 2 * (2 * (f + f2) + 1) = (4 * f + 1) + (4 * f2 + 1) := by lib_int
        _ = b + -b := by rw [← h1, ← h2]
        _ = 2 * 0 := by lib_int
    exact GaussInt.int_odd_ne_even (f + f2) 0 (W36Mul.two_cancel_int _ _ hsum)

/-- y is primary when x and xy are (N(y) odd). -/
theorem prim2_quot (x y : Int × Int) (hy : ∃ k, en y = 2 * k + 1) (hx : Prim2 x) (hxy : Prim2 ((Quad.quad LibInt.intR (-2)).mul x y)) : Prim2 y := by
  obtain ⟨k, hk⟩ := hy
  obtain ⟨u, hu, hpu⟩ := normalize2 y k hk
  have h1 : Prim2 ((Quad.quad LibInt.intR (-2)).mul u ((Quad.quad LibInt.intR (-2)).mul x y)) := by
    rw [show (Quad.quad LibInt.intR (-2)).mul u ((Quad.quad LibInt.intR (-2)).mul x y) = (Quad.quad LibInt.intR (-2)).mul x ((Quad.quad LibInt.intR (-2)).mul u y) by lib_ring]
    exact prim2_mul _ _ hx hpu
  have hu1 := unit_one2 u _ hu hxy h1
  rw [hu1, (Quad.quad LibInt.intR (-2)).one_mul] at hpu
  exact hpu

/-- **Uniqueness of the primary splitting.** -/
theorem uniq_split2 (α β α' β' : Int × Int) (M N s t : Int) (hα : en α = M) (hα' : en α' = M) (hβ' : en β' = N)
    (hst : s * M + t * N = 1) (hM : M ≠ 0) (pα : Prim2 α) (pα' : Prim2 α') (h : (Quad.quad LibInt.intR (-2)).mul α β = (Quad.quad LibInt.intR (-2)).mul α' β') :
    α = α' ∧ β = β' := by
  have hco : (Quad.quad LibInt.intR (-2)).add ((Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).mul (Sq2Coprime.emb s) (cj α)) α) ((Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).mul (Sq2Coprime.emb t) (cj β')) β') = (Quad.quad LibInt.intR (-2)).one := by
    rw [show (Quad.quad LibInt.intR (-2)).add ((Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).mul (Sq2Coprime.emb s) (cj α)) α) ((Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).mul (Sq2Coprime.emb t) (cj β')) β') = (Quad.quad LibInt.intR (-2)).add ((Quad.quad LibInt.intR (-2)).mul (Sq2Coprime.emb s) ((Quad.quad LibInt.intR (-2)).mul α (cj α))) ((Quad.quad LibInt.intR (-2)).mul (Sq2Coprime.emb t) ((Quad.quad LibInt.intR (-2)).mul β' (cj β'))) by lib_ring,
      mul_cj, mul_cj, hα, hβ']
    show (Quad.quad LibInt.intR (-2)).add ((Quad.quad LibInt.intR (-2)).mul (Sq2Coprime.emb s) (Sq2Coprime.emb M)) ((Quad.quad LibInt.intR (-2)).mul (Sq2Coprime.emb t) (Sq2Coprime.emb N)) = _
    rw [Sq2Coprime.emb_mul, Sq2Coprime.emb_mul, ← Sq2Coprime.emb_add, hst]; rfl
  match eeuclid α β' α' _ _ hco ⟨β, by rw [show (Quad.quad LibInt.intR (-2)).mul β' α' = (Quad.quad LibInt.intR (-2)).mul α' β' by lib_ring, ← h]⟩ with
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
    have hw1 : w = (Quad.quad LibInt.intR (-2)).one :=
      unit_one2 w α hgw pα (by rw [show (Quad.quad LibInt.intR (-2)).mul w α = α' by rw [hw]; lib_ring]; exact pα')
    have hαα : α = α' := by rw [hw, hw1]; lib_ring
    refine ⟨hαα, ?_⟩
    have h0 : (Quad.quad LibInt.intR (-2)).mul α ((Quad.quad LibInt.intR (-2)).add β ((Quad.quad LibInt.intR (-2)).neg β')) = (Quad.quad LibInt.intR (-2)).zero := by
      rw [show (Quad.quad LibInt.intR (-2)).mul α ((Quad.quad LibInt.intR (-2)).add β ((Quad.quad LibInt.intR (-2)).neg β')) = (Quad.quad LibInt.intR (-2)).add ((Quad.quad LibInt.intR (-2)).mul α β) ((Quad.quad LibInt.intR (-2)).neg ((Quad.quad LibInt.intR (-2)).mul α β')) by lib_ring, h, ← hαα]; lib_ring
    have := Sq2Coprime.cancel_left α _ (by rw [hα]; exact hM) h0
    calc β = (Quad.quad LibInt.intR (-2)).add ((Quad.quad LibInt.intR (-2)).add β ((Quad.quad LibInt.intR (-2)).neg β')) β' := by lib_ring
      _ = β' := by rw [this]; lib_ring

/-- **Existence of the primary splitting.** -/
theorem prim2_split (γ : Int × Int) (m n : Nat) (s t : Int) (hγ : en γ = Int.ofNat ((m + 1) * (n + 1)))
    (hst : s * Int.ofNat (m + 1) + t * Int.ofNat (n + 1) = 1) (hm : ∃ k, Int.ofNat (m + 1) = 2 * k + 1) (hn : ∃ k, Int.ofNat (n + 1) = 2 * k + 1)
    (pγ : Prim2 γ) : ∃ α β, γ = (Quad.quad LibInt.intR (-2)).mul α β ∧ Prim2 α ∧ Prim2 β ∧ en α = Int.ofNat (m + 1) ∧ en β = Int.ofNat (n + 1) := by
  obtain ⟨km, hkm⟩ := hm
  match Sq2Coprime.ecoprime_split γ m n s t hγ hst with
  | ⟨α0, β0, h0, hα0, hβ0⟩ =>
    match normalize2 α0 km (by rw [hα0]; exact hkm) with
    | ⟨u, gu, pu⟩ =>
      have uc : (Quad.quad LibInt.intR (-2)).mul u (cj u) = (Quad.quad LibInt.intR (-2)).one := by rw [mul_cj, gu]; rfl
      have hβn : en ((Quad.quad LibInt.intR (-2)).mul (cj u) β0) = Int.ofNat (n + 1) := by
        rw [en_mul, show en (cj u) = en u from en_cj u, gu, hβ0]; lib_int
      have hsplit : γ = (Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).mul u α0) ((Quad.quad LibInt.intR (-2)).mul (cj u) β0) := by
        rw [h0, show (Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).mul u α0) ((Quad.quad LibInt.intR (-2)).mul (cj u) β0) = (Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).mul u (cj u)) ((Quad.quad LibInt.intR (-2)).mul α0 β0) by lib_ring, uc]; lib_ring
      refine ⟨(Quad.quad LibInt.intR (-2)).mul u α0, (Quad.quad LibInt.intR (-2)).mul (cj u) β0, hsplit, pu,
        prim2_quot _ _ (by rw [hβn]; exact hn) pu (by rw [← hsplit]; exact pγ),
        by rw [en_mul, gu, hα0]; lib_int, hβn⟩

end Sq2Unique

#print axioms Sq2Unique.mul1
#print axioms Sq2Unique.mul2
#print axioms Sq2Unique.prim2_AB
#print axioms Sq2Unique.prim2_mul
#print axioms Sq2Unique.neg_mul'
#print axioms Sq2Unique.normalize2
#print axioms Sq2Unique.unit_pm
#print axioms Sq2Unique.unit_one2
#print axioms Sq2Unique.prim2_quot
#print axioms Sq2Unique.uniq_split2
#print axioms Sq2Unique.prim2_split
