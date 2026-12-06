/-
  lang/HeckeMult3 — T50, cycle 615: **the theta series of every multiplicative weight on primary Eisenstein integers is multiplicative**:
  for w : ℤ[ω] → ℤ[ω] with w(αβ) = w(α)w(β) (e.g. w(α) = α^k, the Hecke characters of ℚ(√−3) of ∞-type k, conductor 3),
    c_w(n) = Σ_{α ≡ 1 (mod 3), N(α) = n} w(α)   satisfies   c_w(mn) = c_w(m) c_w(n)  for coprime m, n prime to 3.
  The finite enumeration is box3 n = HeckeMult.box (4n) (|a|, |b| ≤ 4N since 4N = (2a − b)² + 3b² = (2b − a)² + 3a²).
    abs_le3, idv3_iff, pd3_iff, cw3, hecke_mult3, hecke_mult3_pow
  (Port of HeckeMultW with EisUnique3.prim3_split/uniq3_split.) For k = 1 the c_w(p) are the a_p of 27a (y² + y = x³).
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import W1.lang.EisUnique3
import W1.lang.HeckeMultW

namespace HeckeMult3

open FTAChain DetChain LibInt LibGcd YMChain FiniteRecChain EisEuclid EisPrim EisUnique3

abbrev box3 (n : Nat) : List (Int × Int) := HeckeMult.box (4 * n)

theorem abs_one3 (a b : Int) (n : Nat) (h : a * a + -(a * b) + b * b = Int.ofNat n) : Int.natAbs b ≤ 4 * n := by
  have h4 : Int.ofNat (Int.natAbs (2 * a + -b) * Int.natAbs (2 * a + -b) + 3 * (Int.natAbs b * Int.natAbs b)) = Int.ofNat (4 * n) := by
    show Int.ofNat (Int.natAbs (2 * a + -b) * Int.natAbs (2 * a + -b)) + 3 * Int.ofNat (Int.natAbs b * Int.natAbs b) = 4 * Int.ofNat n
    rw [GaussEuclid.nas, GaussEuclid.nas, ← h]; lib_int
  have h4' := Int.ofNat.inj h4
  calc Int.natAbs b ≤ Int.natAbs b * Int.natAbs b := HeckeMult.le_sq _
    _ ≤ 3 * (Int.natAbs b * Int.natAbs b) := Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ (Nat.le_succ_of_le (Nat.le_succ 1)))
    _ ≤ _ := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq h4')

/-- N(z) = n ⇒ |z.1|, |z.2| ≤ 4n. -/
theorem abs_le3 (z : Int × Int) (n : Nat) (h : en z = Int.ofNat n) : Int.natAbs z.1 ≤ 4 * n ∧ Int.natAbs z.2 ≤ 4 * n :=
  ⟨abs_one3 z.2 z.1 n (by rw [← h]; unfold en; lib_int), abs_one3 z.1 z.2 n h⟩

def PD3 (n : Nat) (z : Int × Int) : Prop := en z = Int.ofNat n ∧ Prim3 z

theorem pd3_iff (n : Nat) (z : Int × Int) :
    (en z = Int.ofNat n ∧ (ZMod.md 2 (Int.natAbs (z.1 + -1)) = 0 ∧ ZMod.md 2 (Int.natAbs z.2) = 0)) ↔ PD3 n z := by
  constructor
  · intro ⟨h1, h2, h3⟩
    obtain ⟨e, he⟩ := (HeckeMult.idv_iff 2 _).mpr h2
    obtain ⟨f, hf⟩ := (HeckeMult.idv_iff 2 _).mpr h3
    exact ⟨h1, e, f, by calc z.1 = (z.1 + -1) + 1 := by lib_int
                              _ = 3 * e + 1 := by rw [he]; rfl, hf⟩
  · intro ⟨h1, e, f, he, hf⟩
    exact ⟨h1, (HeckeMult.idv_iff 2 _).mp ⟨e, by rw [he]; show 3 * e + 1 + -1 = 3 * e; lib_int⟩, (HeckeMult.idv_iff 2 _).mp ⟨f, hf⟩⟩

instance (n : Nat) (z : Int × Int) : Decidable (PD3 n z) := decidable_of_iff _ (pd3_iff n z)

theorem zsum3 {A : Type} : ∀ l : List A, sumK (Cyclo3.cyc3 LibInt.intR) (fun _ => (Cyclo3.cyc3 LibInt.intR).zero) l = (Cyclo3.cyc3 LibInt.intR).zero
  | [] => rfl
  | _ :: l => by show (Cyclo3.cyc3 LibInt.intR).add (Cyclo3.cyc3 LibInt.intR).zero (sumK (Cyclo3.cyc3 LibInt.intR) (fun _ => (Cyclo3.cyc3 LibInt.intR).zero) l) = _; rw [zsum3 l]; exact (Cyclo3.cyc3 LibInt.intR).zero_add _

def I3 (n : Nat) (z : Int × Int) : Int × Int := if PD3 n z then (Cyclo3.cyc3 LibInt.intR).one else (Cyclo3.cyc3 LibInt.intR).zero

theorem I3_pos (n : Nat) (z : Int × Int) (h : PD3 n z) : I3 n z = (Cyclo3.cyc3 LibInt.intR).one := ite_pos' _ _ h
theorem I3_neg (n : Nat) (z : Int × Int) (h : ¬ PD3 n z) : I3 n z = (Cyclo3.cyc3 LibInt.intR).zero := ite_neg' _ _ h

/-- c_w(n) = Σ_{α ≡ 1 (3), N(α) = n} w(α). -/
def cw3 (w : Int × Int → Int × Int) (n : Nat) : Int × Int := sumK (Cyclo3.cyc3 LibInt.intR) (fun z => (Cyclo3.cyc3 LibInt.intR).mul (I3 n z) (w z)) (box3 n)

/-- **c_w(mn) = c_w(m) c_w(n)** for coprime m, n prime to 3 and multiplicative w on ℤ[ω]. -/
theorem hecke_mult3 (w : Int × Int → Int × Int) (hw : ∀ α β, w ((Cyclo3.cyc3 LibInt.intR).mul α β) = (Cyclo3.cyc3 LibInt.intR).mul (w α) (w β)) (m n : Nat) (s t : Int) (hst : s * Int.ofNat (m + 1) + t * Int.ofNat (n + 1) = 1)
    (hm : C3 (Int.ofNat (m + 1))) (hn : C3 (Int.ofNat (n + 1))) :
    cw3 w ((m + 1) * (n + 1)) = (Cyclo3.cyc3 LibInt.intR).mul (cw3 w (m + 1)) (cw3 w (n + 1)) := by
  have hM0 : Int.ofNat (m + 1) ≠ 0 := fun e => Nat.noConfusion (Int.ofNat.inj e)
  -- product of primaries of norms m, n is primary of norm mn
  have hprod : ∀ α β, PD3 (m + 1) α → PD3 (n + 1) β → PD3 ((m + 1) * (n + 1)) ((Cyclo3.cyc3 LibInt.intR).mul α β) := fun α β ⟨h1, p1⟩ ⟨h2, p2⟩ =>
    ⟨by rw [en_mul, h1, h2]; rfl, prim3_mul _ _ p1 p2⟩
  -- Step A: expand c_m c_n with a δ over γ
  have stepA : (Cyclo3.cyc3 LibInt.intR).mul (cw3 w (m + 1)) (cw3 w (n + 1))
      = sumK (Cyclo3.cyc3 LibInt.intR) (fun α => sumK (Cyclo3.cyc3 LibInt.intR) (fun β => sumK (Cyclo3.cyc3 LibInt.intR) (fun γ => (Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul (I3 (m + 1) α) (I3 (n + 1) β)) (delta (Cyclo3.cyc3 LibInt.intR) γ ((Cyclo3.cyc3 LibInt.intR).mul α β))) (w γ)) (box3 ((m + 1) * (n + 1)))) (box3 (n + 1))) (box3 (m + 1)) := by
    unfold cw3; rw [sumK_mul]
    refine sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ (fun α => ?_) _
    rw [mul_sumK]
    refine sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ (fun β => ?_) _
    by_cases hα : PD3 (m + 1) α
    · by_cases hβ : PD3 (n + 1) β
      · rw [I3_pos _ _ hα, I3_pos _ _ hβ]
        have hb := abs_le3 _ _ (hprod α β hα hβ).1
        have e := HeckeMult.pick_box (Cyclo3.cyc3 LibInt.intR) (fun γ => w γ) ((Cyclo3.cyc3 LibInt.intR).mul α β) _ hb.1 hb.2
        rw [show sumK (Cyclo3.cyc3 LibInt.intR) (fun γ => (Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul (Cyclo3.cyc3 LibInt.intR).one (Cyclo3.cyc3 LibInt.intR).one) (delta (Cyclo3.cyc3 LibInt.intR) γ ((Cyclo3.cyc3 LibInt.intR).mul α β))) (w γ)) (box3 ((m + 1) * (n + 1)))
            = sumK (Cyclo3.cyc3 LibInt.intR) (fun γ => (Cyclo3.cyc3 LibInt.intR).mul (delta (Cyclo3.cyc3 LibInt.intR) γ ((Cyclo3.cyc3 LibInt.intR).mul α β)) (w γ)) (box3 ((m + 1) * (n + 1))) from sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ (fun γ => by lib_ring) _, e, hw]
        lib_ring
      · rw [I3_neg _ _ hβ]
        rw [sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ (fun γ => show (Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul (I3 (m + 1) α) (Cyclo3.cyc3 LibInt.intR).zero) (delta (Cyclo3.cyc3 LibInt.intR) γ ((Cyclo3.cyc3 LibInt.intR).mul α β))) (w γ) = (Cyclo3.cyc3 LibInt.intR).zero by lib_ring)]
        rw [zsum3]; lib_ring
    · rw [I3_neg _ _ hα]
      rw [sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ (fun γ => show (Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul (Cyclo3.cyc3 LibInt.intR).zero (I3 (n + 1) β)) (delta (Cyclo3.cyc3 LibInt.intR) γ ((Cyclo3.cyc3 LibInt.intR).mul α β))) (w γ) = (Cyclo3.cyc3 LibInt.intR).zero by lib_ring)]
      rw [zsum3]; lib_ring

  rw [stepA]
  -- swap to Σ_γ Σ_α Σ_β
  rw [sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ (fun α => sumK_swap (Cyclo3.cyc3 LibInt.intR) _ _ _)]
  rw [sumK_swap (Cyclo3.cyc3 LibInt.intR)]
  unfold cw3
  refine sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ (fun γ => ?_) _
  have e1 : sumK (Cyclo3.cyc3 LibInt.intR) (fun α => sumK (Cyclo3.cyc3 LibInt.intR) (fun β => (Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul (I3 (m + 1) α) (I3 (n + 1) β)) (delta (Cyclo3.cyc3 LibInt.intR) γ ((Cyclo3.cyc3 LibInt.intR).mul α β))) (w γ)) (box3 (n + 1))) (box3 (m + 1))
      = (Cyclo3.cyc3 LibInt.intR).mul (sumK (Cyclo3.cyc3 LibInt.intR) (fun α => sumK (Cyclo3.cyc3 LibInt.intR) (fun β => (Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul (I3 (m + 1) α) (I3 (n + 1) β)) (delta (Cyclo3.cyc3 LibInt.intR) γ ((Cyclo3.cyc3 LibInt.intR).mul α β))) (box3 (n + 1))) (box3 (m + 1))) (w γ) := by
    rw [sumK_mul]; exact sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ (fun α => by rw [sumK_mul]) _
  rw [e1]
  by_cases hγ : PD3 ((m + 1) * (n + 1)) γ
  · rw [I3_pos _ _ hγ]
    match prim3_split γ m n s t hγ.1 hst hm hn hγ.2 with
    | ⟨α0, β0, h0, pα0, pβ0, nα0, nβ0⟩ =>
      have pt : ∀ α β, (Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul (I3 (m + 1) α) (I3 (n + 1) β)) (delta (Cyclo3.cyc3 LibInt.intR) γ ((Cyclo3.cyc3 LibInt.intR).mul α β)) = (Cyclo3.cyc3 LibInt.intR).mul (delta (Cyclo3.cyc3 LibInt.intR) α α0) (delta (Cyclo3.cyc3 LibInt.intR) β β0) := by
        intro α β
        by_cases hαβ : PD3 (m + 1) α ∧ PD3 (n + 1) β ∧ γ = (Cyclo3.cyc3 LibInt.intR).mul α β
        · match hαβ with
          | ⟨hα, hβ, hg⟩ =>
            have u := uniq_split3 α β α0 β0 _ _ s t hα.1 nα0 nβ0 hst hM0 hα.2 pα0 (hg.symm.trans h0)
            rw [I3_pos _ _ hα, I3_pos _ _ hβ, ← u.1, ← u.2]
            unfold delta; rw [ite_pos' _ _ hg, ite_pos' _ _ rfl, ite_pos' _ _ rfl]; lib_ring
        · by_cases he : α = α0 ∧ β = β0
          · exfalso; apply hαβ
            rw [he.1, he.2]; exact ⟨⟨nα0, pα0⟩, ⟨nβ0, pβ0⟩, h0⟩
          · have rhs : (Cyclo3.cyc3 LibInt.intR).mul (delta (Cyclo3.cyc3 LibInt.intR) α α0) (delta (Cyclo3.cyc3 LibInt.intR) β β0) = (Cyclo3.cyc3 LibInt.intR).zero := by
              unfold delta
              by_cases h1 : α = α0
              · rw [ite_neg' _ _ (fun h2 => he ⟨h1, h2⟩), ite_pos' _ _ h1]; lib_ring
              · rw [ite_neg' _ _ h1]; lib_ring
            rw [rhs]
            by_cases hα : PD3 (m + 1) α
            · by_cases hβ : PD3 (n + 1) β
              · have hg : ¬ γ = (Cyclo3.cyc3 LibInt.intR).mul α β := fun hg => hαβ ⟨hα, hβ, hg⟩
                unfold delta; rw [ite_neg' _ _ hg]; lib_ring
              · rw [I3_neg _ _ hβ]; lib_ring
            · rw [I3_neg _ _ hα]; lib_ring
      rw [sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ (fun α => sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ (fun β => pt α β) _)]
      have ba := abs_le3 α0 _ nα0
      have bb := abs_le3 β0 _ nβ0
      rw [sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ (fun α => by rw [← mul_sumK, HeckeMult.count_box (Cyclo3.cyc3 LibInt.intR) β0 _ bb.1 bb.2])]
      rw [sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ (fun α => show (Cyclo3.cyc3 LibInt.intR).mul (delta (Cyclo3.cyc3 LibInt.intR) α α0) (Cyclo3.cyc3 LibInt.intR).one = (Cyclo3.cyc3 LibInt.intR).mul (delta (Cyclo3.cyc3 LibInt.intR) α α0) (Cyclo3.cyc3 LibInt.intR).one from rfl), ← sumK_mul,
        HeckeMult.count_box (Cyclo3.cyc3 LibInt.intR) α0 _ ba.1 ba.2]
      lib_ring
  · rw [I3_neg _ _ hγ]
    have pt : ∀ α β, (Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul (I3 (m + 1) α) (I3 (n + 1) β)) (delta (Cyclo3.cyc3 LibInt.intR) γ ((Cyclo3.cyc3 LibInt.intR).mul α β)) = (Cyclo3.cyc3 LibInt.intR).zero := by
      intro α β
      by_cases hα : PD3 (m + 1) α
      · by_cases hβ : PD3 (n + 1) β
        · have hg : ¬ γ = (Cyclo3.cyc3 LibInt.intR).mul α β := fun hg => hγ (by rw [hg]; exact hprod α β hα hβ)
          unfold delta; rw [ite_neg' _ _ hg]; lib_ring
        · rw [I3_neg _ _ hβ]; lib_ring
      · rw [I3_neg _ _ hα]; lib_ring
    rw [sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ (fun α => sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ (fun β => pt α β) _)]
    rw [sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ (fun α => zsum3 _), zsum3]

/-- **The Hecke characters α ↦ α^k of ℚ(√−3)**: c_k(mn) = c_k(m) c_k(n). -/
theorem hecke_mult3_pow (k : Nat) (m n : Nat) (s t : Int) (hst : s * Int.ofNat (m + 1) + t * Int.ofNat (n + 1) = 1)
    (hm : C3 (Int.ofNat (m + 1))) (hn : C3 (Int.ofNat (n + 1))) :
    cw3 (fun z => Frobenius.pw (Cyclo3.cyc3 LibInt.intR) z k) ((m + 1) * (n + 1)) =
      (Cyclo3.cyc3 LibInt.intR).mul (cw3 (fun z => Frobenius.pw (Cyclo3.cyc3 LibInt.intR) z k) (m + 1)) (cw3 (fun z => Frobenius.pw (Cyclo3.cyc3 LibInt.intR) z k) (n + 1)) :=
  hecke_mult3 _ (fun α β => Frobenius.pw_mul _ α β k) m n s t hst hm hn

end HeckeMult3

#print axioms HeckeMult3.abs_one3
#print axioms HeckeMult3.abs_le3
#print axioms HeckeMult3.pd3_iff
#print axioms HeckeMult3.zsum3
#print axioms HeckeMult3.I3_pos
#print axioms HeckeMult3.I3_neg
#print axioms HeckeMult3.hecke_mult3
#print axioms HeckeMult3.hecke_mult3_pow
#print axioms HeckeMult3.cw3
