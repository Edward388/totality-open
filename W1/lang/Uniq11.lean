/-
  lang/Uniq11 — T48/T50, cycle 650: the unique splitting into H11-elements (Prim11) in ℤ[(1+√−11)/2]:
    prim11_quot, uniq_split11, prim11_split   (norms prime to 11; port of Sq2Unique)
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import W1.lang.Prim11

namespace Uniq11

open FTAChain DetChain LibInt Euc11 Prim11

/-- y ∈ H11 when x and xy are (11 ∤ N(y)). -/
theorem prim11_quot (x y : Int × Int) (hy : ∀ k, en y ≠ 11 * k) (hx : Prim11 x) (hxy : Prim11 ((Ring11.ring11 LibInt.intR).mul x y)) : Prim11 y := by
  obtain ⟨u, hu, hpu⟩ := normalize11 y hy
  have h1 : Prim11 ((Ring11.ring11 LibInt.intR).mul u ((Ring11.ring11 LibInt.intR).mul x y)) := by
    rw [show (Ring11.ring11 LibInt.intR).mul u ((Ring11.ring11 LibInt.intR).mul x y) = (Ring11.ring11 LibInt.intR).mul x ((Ring11.ring11 LibInt.intR).mul u y) by lib_ring]
    exact prim11_mul _ _ hx hpu
  have hu1 := unit_one11 u _ hu hxy h1
  rw [hu1, (Ring11.ring11 LibInt.intR).one_mul] at hpu
  exact hpu

/-- **Uniqueness of the primary splitting.** -/
theorem uniq_split11 (α β α' β' : Int × Int) (M N s t : Int) (hα : en α = M) (hα' : en α' = M) (hβ' : en β' = N)
    (hst : s * M + t * N = 1) (hM : M ≠ 0) (pα : Prim11 α) (pα' : Prim11 α') (h : (Ring11.ring11 LibInt.intR).mul α β = (Ring11.ring11 LibInt.intR).mul α' β') :
    α = α' ∧ β = β' := by
  have hco : (Ring11.ring11 LibInt.intR).add ((Ring11.ring11 LibInt.intR).mul ((Ring11.ring11 LibInt.intR).mul (Cop11.emb s) (cj α)) α) ((Ring11.ring11 LibInt.intR).mul ((Ring11.ring11 LibInt.intR).mul (Cop11.emb t) (cj β')) β') = (Ring11.ring11 LibInt.intR).one := by
    rw [show (Ring11.ring11 LibInt.intR).add ((Ring11.ring11 LibInt.intR).mul ((Ring11.ring11 LibInt.intR).mul (Cop11.emb s) (cj α)) α) ((Ring11.ring11 LibInt.intR).mul ((Ring11.ring11 LibInt.intR).mul (Cop11.emb t) (cj β')) β') = (Ring11.ring11 LibInt.intR).add ((Ring11.ring11 LibInt.intR).mul (Cop11.emb s) ((Ring11.ring11 LibInt.intR).mul α (cj α))) ((Ring11.ring11 LibInt.intR).mul (Cop11.emb t) ((Ring11.ring11 LibInt.intR).mul β' (cj β'))) by lib_ring,
      mul_cj, mul_cj, hα, hβ']
    show (Ring11.ring11 LibInt.intR).add ((Ring11.ring11 LibInt.intR).mul (Cop11.emb s) (Cop11.emb M)) ((Ring11.ring11 LibInt.intR).mul (Cop11.emb t) (Cop11.emb N)) = _
    rw [Cop11.emb_mul, Cop11.emb_mul, ← Cop11.emb_add, hst]; rfl
  match eeuclid α β' α' _ _ hco ⟨β, by rw [show (Ring11.ring11 LibInt.intR).mul β' α' = (Ring11.ring11 LibInt.intR).mul α' β' by lib_ring, ← h]⟩ with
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
    have hw1 : w = (Ring11.ring11 LibInt.intR).one :=
      unit_one11 w α hgw pα (by rw [show (Ring11.ring11 LibInt.intR).mul w α = α' by rw [hw]; lib_ring]; exact pα')
    have hαα : α = α' := by rw [hw, hw1]; lib_ring
    refine ⟨hαα, ?_⟩
    have h0 : (Ring11.ring11 LibInt.intR).mul α ((Ring11.ring11 LibInt.intR).add β ((Ring11.ring11 LibInt.intR).neg β')) = (Ring11.ring11 LibInt.intR).zero := by
      rw [show (Ring11.ring11 LibInt.intR).mul α ((Ring11.ring11 LibInt.intR).add β ((Ring11.ring11 LibInt.intR).neg β')) = (Ring11.ring11 LibInt.intR).add ((Ring11.ring11 LibInt.intR).mul α β) ((Ring11.ring11 LibInt.intR).neg ((Ring11.ring11 LibInt.intR).mul α β')) by lib_ring, h, ← hαα]; lib_ring
    have := Cop11.cancel_left α _ (by rw [hα]; exact hM) h0
    calc β = (Ring11.ring11 LibInt.intR).add ((Ring11.ring11 LibInt.intR).add β ((Ring11.ring11 LibInt.intR).neg β')) β' := by lib_ring
      _ = β' := by rw [this]; lib_ring

/-- **Existence of the primary splitting.** -/
theorem prim11_split (γ : Int × Int) (m n : Nat) (s t : Int) (hγ : en γ = Int.ofNat ((m + 1) * (n + 1)))
    (hst : s * Int.ofNat (m + 1) + t * Int.ofNat (n + 1) = 1) (hm : ∀ k, Int.ofNat (m + 1) ≠ 11 * k) (hn : ∀ k, Int.ofNat (n + 1) ≠ 11 * k)
    (pγ : Prim11 γ) : ∃ α β, γ = (Ring11.ring11 LibInt.intR).mul α β ∧ Prim11 α ∧ Prim11 β ∧ en α = Int.ofNat (m + 1) ∧ en β = Int.ofNat (n + 1) := by
  match Cop11.ecoprime_split γ m n s t hγ hst with
  | ⟨α0, β0, h0, hα0, hβ0⟩ =>
    match normalize11 α0 (by rw [hα0]; exact hm) with
    | ⟨u, gu, pu⟩ =>
      have uc : (Ring11.ring11 LibInt.intR).mul u (cj u) = (Ring11.ring11 LibInt.intR).one := by rw [mul_cj, gu]; rfl
      have hβn : en ((Ring11.ring11 LibInt.intR).mul (cj u) β0) = Int.ofNat (n + 1) := by
        rw [en_mul, show en (cj u) = en u from en_cj u, gu, hβ0]; lib_int
      have hsplit : γ = (Ring11.ring11 LibInt.intR).mul ((Ring11.ring11 LibInt.intR).mul u α0) ((Ring11.ring11 LibInt.intR).mul (cj u) β0) := by
        rw [h0, show (Ring11.ring11 LibInt.intR).mul ((Ring11.ring11 LibInt.intR).mul u α0) ((Ring11.ring11 LibInt.intR).mul (cj u) β0) = (Ring11.ring11 LibInt.intR).mul ((Ring11.ring11 LibInt.intR).mul u (cj u)) ((Ring11.ring11 LibInt.intR).mul α0 β0) by lib_ring, uc]; lib_ring
      refine ⟨(Ring11.ring11 LibInt.intR).mul u α0, (Ring11.ring11 LibInt.intR).mul (cj u) β0, hsplit, pu,
        prim11_quot _ _ (by rw [hβn]; exact hn) pu (by rw [← hsplit]; exact pγ),
        by rw [en_mul, gu, hα0]; lib_int, hβn⟩

end Uniq11

#print axioms Uniq11.prim11_quot
#print axioms Uniq11.uniq_split11
#print axioms Uniq11.prim11_split
