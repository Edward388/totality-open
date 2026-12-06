/-
  lang/HeckeMult11 — T48/T50, cycle 651: **the theta series of 121b's Hecke character class is multiplicative**: for every
  multiplicative w on ℤ[θ], θ = (1 + √−11)/2,  c_w(n) = Σ_{α ∈ H11, N(α) = n} w(α)  satisfies c_w(mn) = c_w(m)c_w(n) for coprime m, n
  prime to 11.  Enumeration box11 n = HeckeMult.box (4n) (4N = (2a + b)² + 7b²).
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import W1.lang.Uniq11
import W1.lang.HeckeMultW

namespace HeckeMult11

open FTAChain DetChain LibInt LibGcd YMChain FiniteRecChain Euc11 Prim11 Uniq11

abbrev box11 (n : Nat) : List (Int × Int) := HeckeMult.box (12 * n)

/-- N(z) = n ⇒ |z.1|, |z.2| ≤ 12n  (11a² + (a + 6b)² = 12N, (2a + b)² + 11b² = 4N). -/
theorem abs_le11 (z : Int × Int) (n : Nat) (h : en z = Int.ofNat n) : Int.natAbs z.1 ≤ 12 * n ∧ Int.natAbs z.2 ≤ 12 * n := by
  have hn : nrm z = n := Int.ofNat.inj (by rw [nrm_cast]; exact h)
  have h4 := four_nrm z
  rw [hn] at h4
  have h8 : 11 * (Int.natAbs z.1 * Int.natAbs z.1) + Int.natAbs (z.1 + 6 * z.2) * Int.natAbs (z.1 + 6 * z.2) = 12 * n := Int.ofNat.inj (by
    show 11 * Int.ofNat (Int.natAbs z.1 * Int.natAbs z.1) + Int.ofNat (Int.natAbs (z.1 + 6 * z.2) * Int.natAbs (z.1 + 6 * z.2)) = 12 * Int.ofNat n
    rw [GaussEuclid.nas, GaussEuclid.nas, ← h]; unfold en; lib_int)
  have seven : ∀ X : Nat, X ≤ 11 * (X * X) := fun X => Nat.le_trans (HeckeMult.le_sq X) (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ (Nat.le_add_left 1 10)))
  constructor
  · exact Nat.le_trans (seven _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq h8))
  · exact Nat.le_trans (seven _) (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_of_eq h4.symm) (Nat.mul_le_mul_right n (Nat.le_add_right 4 8))))

def PD11 (n : Nat) (z : Int × Int) : Prop := en z = Int.ofNat n ∧ Prim11 z

theorem prim11_iff (z : Int × Int) :
    (ZMod.md 10 (Int.natAbs (rho z - 1)) = 0 ∨ ZMod.md 10 (Int.natAbs (rho z - 3)) = 0 ∨ ZMod.md 10 (Int.natAbs (rho z - 4)) = 0 ∨ ZMod.md 10 (Int.natAbs (rho z - 5)) = 0 ∨ ZMod.md 10 (Int.natAbs (rho z - 9)) = 0) ↔ Prim11 z := by
  constructor
  · intro h
    rcases h with h | h | h | h | h
    · obtain ⟨e, he⟩ := (HeckeMult.idv_iff 10 _).mpr h
      exact ⟨e, (Or.inl (by calc rho z = (rho z - 1) + 1 := by lib_int
          _ = _ := by rw [he]; rfl))⟩
    · obtain ⟨e, he⟩ := (HeckeMult.idv_iff 10 _).mpr h
      exact ⟨e, (Or.inr (Or.inl (by calc rho z = (rho z - 3) + 3 := by lib_int
          _ = _ := by rw [he]; rfl)))⟩
    · obtain ⟨e, he⟩ := (HeckeMult.idv_iff 10 _).mpr h
      exact ⟨e, (Or.inr (Or.inr (Or.inl (by calc rho z = (rho z - 4) + 4 := by lib_int
          _ = _ := by rw [he]; rfl))))⟩
    · obtain ⟨e, he⟩ := (HeckeMult.idv_iff 10 _).mpr h
      exact ⟨e, (Or.inr (Or.inr (Or.inr (Or.inl (by calc rho z = (rho z - 5) + 5 := by lib_int
          _ = _ := by rw [he]; rfl)))))⟩
    · obtain ⟨e, he⟩ := (HeckeMult.idv_iff 10 _).mpr h
      exact ⟨e, (Or.inr (Or.inr (Or.inr (Or.inr (by calc rho z = (rho z - 9) + 9 := by lib_int
          _ = _ := by rw [he]; rfl)))))⟩
  · intro ⟨e, h⟩
    rcases h with h | h | h | h | h
    · exact (Or.inl ((HeckeMult.idv_iff 10 _).mp ⟨e, by rw [h]; show 11 * e + 1 - 1 = 11 * e; lib_int⟩))
    · exact (Or.inr (Or.inl ((HeckeMult.idv_iff 10 _).mp ⟨e, by rw [h]; show 11 * e + 3 - 3 = 11 * e; lib_int⟩)))
    · exact (Or.inr (Or.inr (Or.inl ((HeckeMult.idv_iff 10 _).mp ⟨e, by rw [h]; show 11 * e + 4 - 4 = 11 * e; lib_int⟩))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inl ((HeckeMult.idv_iff 10 _).mp ⟨e, by rw [h]; show 11 * e + 5 - 5 = 11 * e; lib_int⟩)))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr ((HeckeMult.idv_iff 10 _).mp ⟨e, by rw [h]; show 11 * e + 9 - 9 = 11 * e; lib_int⟩)))))

instance (z : Int × Int) : Decidable (Prim11 z) := decidable_of_iff _ (prim11_iff z)

instance (n : Nat) (z : Int × Int) : Decidable (PD11 n z) := inferInstanceAs (Decidable (_ ∧ _))

theorem zsum11 {A : Type} : ∀ l : List A, sumK (Ring11.ring11 LibInt.intR) (fun _ => (Ring11.ring11 LibInt.intR).zero) l = (Ring11.ring11 LibInt.intR).zero
  | [] => rfl
  | _ :: l => by show (Ring11.ring11 LibInt.intR).add (Ring11.ring11 LibInt.intR).zero (sumK (Ring11.ring11 LibInt.intR) (fun _ => (Ring11.ring11 LibInt.intR).zero) l) = _; rw [zsum11 l]; exact (Ring11.ring11 LibInt.intR).zero_add _

def I11 (n : Nat) (z : Int × Int) : Int × Int := if PD11 n z then (Ring11.ring11 LibInt.intR).one else (Ring11.ring11 LibInt.intR).zero

theorem I11_pos (n : Nat) (z : Int × Int) (h : PD11 n z) : I11 n z = (Ring11.ring11 LibInt.intR).one := ite_pos' _ _ h
theorem I11_neg (n : Nat) (z : Int × Int) (h : ¬ PD11 n z) : I11 n z = (Ring11.ring11 LibInt.intR).zero := ite_neg' _ _ h

/-- c_w(n) = Σ_{α ≡ 1 (3), N(α) = n} w(α). -/
def cw11 (w : Int × Int → Int × Int) (n : Nat) : Int × Int := sumK (Ring11.ring11 LibInt.intR) (fun z => (Ring11.ring11 LibInt.intR).mul (I11 n z) (w z)) (box11 n)

/-- **c_w(mn) = c_w(m) c_w(n)** for coprime m, n prime to 3 and multiplicative w on ℤ[ω]. -/
theorem hecke_mult11 (w : Int × Int → Int × Int) (hw : ∀ α β, w ((Ring11.ring11 LibInt.intR).mul α β) = (Ring11.ring11 LibInt.intR).mul (w α) (w β)) (m n : Nat) (s t : Int) (hst : s * Int.ofNat (m + 1) + t * Int.ofNat (n + 1) = 1)
    (hm : ∀ k, Int.ofNat (m + 1) ≠ 11 * k) (hn : ∀ k, Int.ofNat (n + 1) ≠ 11 * k) :
    cw11 w ((m + 1) * (n + 1)) = (Ring11.ring11 LibInt.intR).mul (cw11 w (m + 1)) (cw11 w (n + 1)) := by
  have hM0 : Int.ofNat (m + 1) ≠ 0 := fun e => Nat.noConfusion (Int.ofNat.inj e)
  -- product of primaries of norms m, n is primary of norm mn
  have hprod : ∀ α β, PD11 (m + 1) α → PD11 (n + 1) β → PD11 ((m + 1) * (n + 1)) ((Ring11.ring11 LibInt.intR).mul α β) := fun α β ⟨h1, p1⟩ ⟨h2, p2⟩ =>
    ⟨by rw [en_mul, h1, h2]; rfl, prim11_mul _ _ p1 p2⟩
  -- Step A: expand c_m c_n with a δ over γ
  have stepA : (Ring11.ring11 LibInt.intR).mul (cw11 w (m + 1)) (cw11 w (n + 1))
      = sumK (Ring11.ring11 LibInt.intR) (fun α => sumK (Ring11.ring11 LibInt.intR) (fun β => sumK (Ring11.ring11 LibInt.intR) (fun γ => (Ring11.ring11 LibInt.intR).mul ((Ring11.ring11 LibInt.intR).mul ((Ring11.ring11 LibInt.intR).mul (I11 (m + 1) α) (I11 (n + 1) β)) (delta (Ring11.ring11 LibInt.intR) γ ((Ring11.ring11 LibInt.intR).mul α β))) (w γ)) (box11 ((m + 1) * (n + 1)))) (box11 (n + 1))) (box11 (m + 1)) := by
    unfold cw11; rw [sumK_mul]
    refine sumK_ext (Ring11.ring11 LibInt.intR) _ _ (fun α => ?_) _
    rw [mul_sumK]
    refine sumK_ext (Ring11.ring11 LibInt.intR) _ _ (fun β => ?_) _
    by_cases hα : PD11 (m + 1) α
    · by_cases hβ : PD11 (n + 1) β
      · rw [I11_pos _ _ hα, I11_pos _ _ hβ]
        have hb := abs_le11 _ _ (hprod α β hα hβ).1
        have e := HeckeMult.pick_box (Ring11.ring11 LibInt.intR) (fun γ => w γ) ((Ring11.ring11 LibInt.intR).mul α β) _ hb.1 hb.2
        rw [show sumK (Ring11.ring11 LibInt.intR) (fun γ => (Ring11.ring11 LibInt.intR).mul ((Ring11.ring11 LibInt.intR).mul ((Ring11.ring11 LibInt.intR).mul (Ring11.ring11 LibInt.intR).one (Ring11.ring11 LibInt.intR).one) (delta (Ring11.ring11 LibInt.intR) γ ((Ring11.ring11 LibInt.intR).mul α β))) (w γ)) (box11 ((m + 1) * (n + 1)))
            = sumK (Ring11.ring11 LibInt.intR) (fun γ => (Ring11.ring11 LibInt.intR).mul (delta (Ring11.ring11 LibInt.intR) γ ((Ring11.ring11 LibInt.intR).mul α β)) (w γ)) (box11 ((m + 1) * (n + 1))) from sumK_ext (Ring11.ring11 LibInt.intR) _ _ (fun γ => by lib_ring) _, e, hw]
        lib_ring
      · rw [I11_neg _ _ hβ]
        rw [sumK_ext (Ring11.ring11 LibInt.intR) _ _ (fun γ => show (Ring11.ring11 LibInt.intR).mul ((Ring11.ring11 LibInt.intR).mul ((Ring11.ring11 LibInt.intR).mul (I11 (m + 1) α) (Ring11.ring11 LibInt.intR).zero) (delta (Ring11.ring11 LibInt.intR) γ ((Ring11.ring11 LibInt.intR).mul α β))) (w γ) = (Ring11.ring11 LibInt.intR).zero by lib_ring)]
        rw [zsum11]; lib_ring
    · rw [I11_neg _ _ hα]
      rw [sumK_ext (Ring11.ring11 LibInt.intR) _ _ (fun γ => show (Ring11.ring11 LibInt.intR).mul ((Ring11.ring11 LibInt.intR).mul ((Ring11.ring11 LibInt.intR).mul (Ring11.ring11 LibInt.intR).zero (I11 (n + 1) β)) (delta (Ring11.ring11 LibInt.intR) γ ((Ring11.ring11 LibInt.intR).mul α β))) (w γ) = (Ring11.ring11 LibInt.intR).zero by lib_ring)]
      rw [zsum11]; lib_ring

  rw [stepA]
  -- swap to Σ_γ Σ_α Σ_β
  rw [sumK_ext (Ring11.ring11 LibInt.intR) _ _ (fun α => sumK_swap (Ring11.ring11 LibInt.intR) _ _ _)]
  rw [sumK_swap (Ring11.ring11 LibInt.intR)]
  unfold cw11
  refine sumK_ext (Ring11.ring11 LibInt.intR) _ _ (fun γ => ?_) _
  have e1 : sumK (Ring11.ring11 LibInt.intR) (fun α => sumK (Ring11.ring11 LibInt.intR) (fun β => (Ring11.ring11 LibInt.intR).mul ((Ring11.ring11 LibInt.intR).mul ((Ring11.ring11 LibInt.intR).mul (I11 (m + 1) α) (I11 (n + 1) β)) (delta (Ring11.ring11 LibInt.intR) γ ((Ring11.ring11 LibInt.intR).mul α β))) (w γ)) (box11 (n + 1))) (box11 (m + 1))
      = (Ring11.ring11 LibInt.intR).mul (sumK (Ring11.ring11 LibInt.intR) (fun α => sumK (Ring11.ring11 LibInt.intR) (fun β => (Ring11.ring11 LibInt.intR).mul ((Ring11.ring11 LibInt.intR).mul (I11 (m + 1) α) (I11 (n + 1) β)) (delta (Ring11.ring11 LibInt.intR) γ ((Ring11.ring11 LibInt.intR).mul α β))) (box11 (n + 1))) (box11 (m + 1))) (w γ) := by
    rw [sumK_mul]; exact sumK_ext (Ring11.ring11 LibInt.intR) _ _ (fun α => by rw [sumK_mul]) _
  rw [e1]
  by_cases hγ : PD11 ((m + 1) * (n + 1)) γ
  · rw [I11_pos _ _ hγ]
    match prim11_split γ m n s t hγ.1 hst hm hn hγ.2 with
    | ⟨α0, β0, h0, pα0, pβ0, nα0, nβ0⟩ =>
      have pt : ∀ α β, (Ring11.ring11 LibInt.intR).mul ((Ring11.ring11 LibInt.intR).mul (I11 (m + 1) α) (I11 (n + 1) β)) (delta (Ring11.ring11 LibInt.intR) γ ((Ring11.ring11 LibInt.intR).mul α β)) = (Ring11.ring11 LibInt.intR).mul (delta (Ring11.ring11 LibInt.intR) α α0) (delta (Ring11.ring11 LibInt.intR) β β0) := by
        intro α β
        by_cases hαβ : PD11 (m + 1) α ∧ PD11 (n + 1) β ∧ γ = (Ring11.ring11 LibInt.intR).mul α β
        · match hαβ with
          | ⟨hα, hβ, hg⟩ =>
            have u := uniq_split11 α β α0 β0 _ _ s t hα.1 nα0 nβ0 hst hM0 hα.2 pα0 (hg.symm.trans h0)
            rw [I11_pos _ _ hα, I11_pos _ _ hβ, ← u.1, ← u.2]
            unfold delta; rw [ite_pos' _ _ hg, ite_pos' _ _ rfl, ite_pos' _ _ rfl]; lib_ring
        · by_cases he : α = α0 ∧ β = β0
          · exfalso; apply hαβ
            rw [he.1, he.2]; exact ⟨⟨nα0, pα0⟩, ⟨nβ0, pβ0⟩, h0⟩
          · have rhs : (Ring11.ring11 LibInt.intR).mul (delta (Ring11.ring11 LibInt.intR) α α0) (delta (Ring11.ring11 LibInt.intR) β β0) = (Ring11.ring11 LibInt.intR).zero := by
              unfold delta
              by_cases h1 : α = α0
              · rw [ite_neg' _ _ (fun h2 => he ⟨h1, h2⟩), ite_pos' _ _ h1]; lib_ring
              · rw [ite_neg' _ _ h1]; lib_ring
            rw [rhs]
            by_cases hα : PD11 (m + 1) α
            · by_cases hβ : PD11 (n + 1) β
              · have hg : ¬ γ = (Ring11.ring11 LibInt.intR).mul α β := fun hg => hαβ ⟨hα, hβ, hg⟩
                unfold delta; rw [ite_neg' _ _ hg]; lib_ring
              · rw [I11_neg _ _ hβ]; lib_ring
            · rw [I11_neg _ _ hα]; lib_ring
      rw [sumK_ext (Ring11.ring11 LibInt.intR) _ _ (fun α => sumK_ext (Ring11.ring11 LibInt.intR) _ _ (fun β => pt α β) _)]
      have ba := abs_le11 α0 _ nα0
      have bb := abs_le11 β0 _ nβ0
      rw [sumK_ext (Ring11.ring11 LibInt.intR) _ _ (fun α => by rw [← mul_sumK, HeckeMult.count_box (Ring11.ring11 LibInt.intR) β0 _ bb.1 bb.2])]
      rw [sumK_ext (Ring11.ring11 LibInt.intR) _ _ (fun α => show (Ring11.ring11 LibInt.intR).mul (delta (Ring11.ring11 LibInt.intR) α α0) (Ring11.ring11 LibInt.intR).one = (Ring11.ring11 LibInt.intR).mul (delta (Ring11.ring11 LibInt.intR) α α0) (Ring11.ring11 LibInt.intR).one from rfl), ← sumK_mul,
        HeckeMult.count_box (Ring11.ring11 LibInt.intR) α0 _ ba.1 ba.2]
      lib_ring
  · rw [I11_neg _ _ hγ]
    have pt : ∀ α β, (Ring11.ring11 LibInt.intR).mul ((Ring11.ring11 LibInt.intR).mul (I11 (m + 1) α) (I11 (n + 1) β)) (delta (Ring11.ring11 LibInt.intR) γ ((Ring11.ring11 LibInt.intR).mul α β)) = (Ring11.ring11 LibInt.intR).zero := by
      intro α β
      by_cases hα : PD11 (m + 1) α
      · by_cases hβ : PD11 (n + 1) β
        · have hg : ¬ γ = (Ring11.ring11 LibInt.intR).mul α β := fun hg => hγ (by rw [hg]; exact hprod α β hα hβ)
          unfold delta; rw [ite_neg' _ _ hg]; lib_ring
        · rw [I11_neg _ _ hβ]; lib_ring
      · rw [I11_neg _ _ hα]; lib_ring
    rw [sumK_ext (Ring11.ring11 LibInt.intR) _ _ (fun α => sumK_ext (Ring11.ring11 LibInt.intR) _ _ (fun β => pt α β) _)]
    rw [sumK_ext (Ring11.ring11 LibInt.intR) _ _ (fun α => zsum11 _), zsum11]

/-- **The Hecke characters α ↦ α^k of ℚ(√−3)**: c_k(mn) = c_k(m) c_k(n). -/
theorem hecke_mult11_pow (k : Nat) (m n : Nat) (s t : Int) (hst : s * Int.ofNat (m + 1) + t * Int.ofNat (n + 1) = 1)
    (hm : ∀ k, Int.ofNat (m + 1) ≠ 11 * k) (hn : ∀ k, Int.ofNat (n + 1) ≠ 11 * k) :
    cw11 (fun z => Frobenius.pw (Ring11.ring11 LibInt.intR) z k) ((m + 1) * (n + 1)) =
      (Ring11.ring11 LibInt.intR).mul (cw11 (fun z => Frobenius.pw (Ring11.ring11 LibInt.intR) z k) (m + 1)) (cw11 (fun z => Frobenius.pw (Ring11.ring11 LibInt.intR) z k) (n + 1)) :=
  hecke_mult11 _ (fun α β => Frobenius.pw_mul _ α β k) m n s t hst hm hn

end HeckeMult11

#print axioms HeckeMult11.abs_le11
#print axioms HeckeMult11.prim11_iff
#print axioms HeckeMult11.zsum11
#print axioms HeckeMult11.I11_pos
#print axioms HeckeMult11.I11_neg
#print axioms HeckeMult11.hecke_mult11
#print axioms HeckeMult11.hecke_mult11_pow
#print axioms HeckeMult11.cw11
