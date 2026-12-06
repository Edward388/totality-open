/-
  lang/HeckeMult — G3 (T43): the coefficients c_n = Σ_{α primary, N(α) = n} α of the theta series of the Hecke character of ℚ(i)
  are multiplicative: c_{mn} = c_m c_n for coprime odd m, n.

  Finite sums: zl n = [0, 1, −1, …, n, −n], box n = zl n × zl n (every z with |z.1|, |z.2| ≤ n exactly once), P n z ⇔ N(z) = n ∧ z primary
  (decidable through md: IDv (k + 1) x ⇔ md k |x| = 0).
    count_zl, sumK_pairs, count_box, abs_le     the counting facts
    idv_iff, primDec                            primary is decidable
    c, hecke_mult                               c_{mn} = c_m c_n            (GaussUnique.prim_split, uniq_split)
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import W1.lang.GaussUnique
import W1.lang.ZMod

namespace HeckeMult

open FTAChain DetChain LibInt GaussEuclid GaussCoprime GaussInt GaussFactor GaussUnique LibGcd YMChain FiniteRecChain

def zl : Nat → List Int
  | 0 => [0]
  | k + 1 => zl k ++ [Int.ofNat (k + 1), Int.negSucc k]

theorem count_zl {R : Type} (Rg : CRing R) (a : Int) : ∀ n, Int.natAbs a ≤ n → sumK Rg (fun x => delta Rg x a) (zl n) = Rg.one
  | 0, h => by
    have : a = 0 := GaussEuclid.natAbs_zero a (Nat.le_antisymm h (Nat.zero_le _))
    show Rg.add (delta Rg 0 a) Rg.zero = Rg.one
    rw [this]; unfold delta; rw [ite_pos' _ _ rfl, add_zero']
  | k + 1, h => by
    show sumK Rg (fun x => delta Rg x a) (zl k ++ [Int.ofNat (k + 1), Int.negSucc k]) = Rg.one
    rw [sumK_append]
    show Rg.add _ (Rg.add (delta Rg (Int.ofNat (k + 1)) a) (Rg.add (delta Rg (Int.negSucc k) a) Rg.zero)) = Rg.one
    cases Nat.lt_or_ge (Int.natAbs a) (k + 1) with
    | inl hl =>
      rw [count_zl Rg a k (Nat.le_of_lt_succ hl)]
      have h1 : ¬ Int.ofNat (k + 1) = a := fun e => by rw [← e] at hl; exact Nat.lt_irrefl _ hl
      have h2 : ¬ Int.negSucc k = a := fun e => by rw [← e] at hl; exact Nat.lt_irrefl _ hl
      unfold delta; rw [ite_neg' _ _ h1, ite_neg' _ _ h2]; lib_ring
    | inr hg =>
      have he : Int.natAbs a = k + 1 := Nat.le_antisymm h hg
      have h0 : sumK Rg (fun x => delta Rg x a) (zl k) = Rg.zero := zero_count Rg a k (by rw [he]; exact Nat.lt_succ_self k)
      rw [h0]
      cases a with
      | ofNat t =>
        have ht : t = k + 1 := he
        rw [ht]; unfold delta; rw [ite_pos' _ _ rfl, ite_neg' _ _ (fun e => Int.noConfusion e)]; lib_ring
      | negSucc t =>
        have ht : t = k := Nat.succ.inj he
        rw [ht]; unfold delta; rw [ite_neg' _ _ (fun e => Int.noConfusion e), ite_pos' _ _ rfl]; lib_ring
where
  zero_count {R : Type} (Rg : CRing R) (a : Int) : ∀ n, n < Int.natAbs a → sumK Rg (fun x => delta Rg x a) (zl n) = Rg.zero
  | 0, h => by
    show Rg.add (delta Rg 0 a) Rg.zero = Rg.zero
    have : ¬ (0 : Int) = a := fun e => by rw [← e] at h; exact Nat.lt_irrefl 0 h
    unfold delta; rw [ite_neg' _ _ this]; lib_ring
  | k + 1, h => by
    show sumK Rg (fun x => delta Rg x a) (zl k ++ [Int.ofNat (k + 1), Int.negSucc k]) = Rg.zero
    rw [sumK_append, zero_count Rg a k (Nat.lt_of_succ_lt h)]
    show Rg.add Rg.zero (Rg.add (delta Rg (Int.ofNat (k + 1)) a) (Rg.add (delta Rg (Int.negSucc k) a) Rg.zero)) = Rg.zero
    have h1 : ¬ Int.ofNat (k + 1) = a := fun e => by rw [← e] at h; exact Nat.lt_irrefl _ h
    have h2 : ¬ Int.negSucc k = a := fun e => by rw [← e] at h; exact Nat.lt_irrefl _ h
    unfold delta; rw [ite_neg' _ _ h1, ite_neg' _ _ h2]; lib_ring

def pairs : List Int → List Int → List (Int × Int)
  | [], _ => []
  | a :: as, bs => bs.map (fun b => (a, b)) ++ pairs as bs

theorem sumK_pairs {R : Type} (Rg : CRing R) (f : Int × Int → R) (bs : List Int) : ∀ as : List Int,
    sumK Rg f (pairs as bs) = sumK Rg (fun a => sumK Rg (fun b => f (a, b)) bs) as
  | [] => rfl
  | a :: as => by
    show sumK Rg f (bs.map (fun b => (a, b)) ++ pairs as bs) = Rg.add _ _
    rw [sumK_append, sumK_map, sumK_pairs Rg f bs as]

def box (n : Nat) : List (Int × Int) := pairs (zl n) (zl n)

theorem delta_pair {R : Type} (Rg : CRing R) (x y : Int × Int) : delta Rg x y = Rg.mul (delta Rg x.1 y.1) (delta Rg x.2 y.2) := by
  unfold delta
  by_cases h1 : x.1 = y.1
  · by_cases h2 : x.2 = y.2
    · rw [ite_pos' _ _ (Prod.ext h1 h2), ite_pos' _ _ h1, ite_pos' _ _ h2]; lib_ring
    · rw [ite_neg' _ _ (fun e => h2 (congrArg Prod.snd e)), ite_pos' _ _ h1, ite_neg' _ _ h2]; lib_ring
  · rw [ite_neg' _ _ (fun e => h1 (congrArg Prod.fst e)), ite_neg' _ _ h1]; lib_ring

theorem count_box {R : Type} (Rg : CRing R) (z : Int × Int) (n : Nat) (h1 : Int.natAbs z.1 ≤ n) (h2 : Int.natAbs z.2 ≤ n) :
    sumK Rg (fun x => delta Rg x z) (box n) = Rg.one := by
  unfold box; rw [sumK_pairs]
  have e : sumK Rg (fun a => sumK Rg (fun b => delta Rg (a, b) z) (zl n)) (zl n)
      = sumK Rg (fun a => Rg.mul (delta Rg a z.1) (sumK Rg (fun b => delta Rg b z.2) (zl n))) (zl n) :=
    sumK_ext Rg _ _ (fun a => by rw [mul_sumK]; exact sumK_ext Rg _ _ (fun b => delta_pair Rg (a, b) z) _) _
  rw [e, sumK_ext Rg _ _ (fun a => by rw [count_zl Rg z.2 n h2]), ← sumK_mul, count_zl Rg z.1 n h1]; lib_ring

theorem pick_box {R : Type} (Rg : CRing R) (F : Int × Int → R) (z : Int × Int) (n : Nat) (h1 : Int.natAbs z.1 ≤ n) (h2 : Int.natAbs z.2 ≤ n) :
    sumK Rg (fun x => Rg.mul (delta Rg x z) (F x)) (box n) = F z := by
  rw [delta_sum, count_box Rg z n h1 h2, Rg.one_mul]

theorem le_sq (a : Nat) : a ≤ a * a := by
  cases a with
  | zero => exact Nat.le_refl 0
  | succ k => exact Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.zero_le k)))

/-- N(z) = n ⇒ |z.1|, |z.2| ≤ n. -/
theorem abs_le (z : Int × Int) (n : Nat) (h : gn z = Int.ofNat n) : Int.natAbs z.1 ≤ n ∧ Int.natAbs z.2 ≤ n := by
  have hn : nrm z = n := Int.ofNat.inj (by rw [nrm_cast]; exact h)
  constructor
  · exact Nat.le_trans (le_sq _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hn))
  · exact Nat.le_trans (le_sq _) (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq hn))

theorem natAbs_negOfNat (j : Nat) : Int.natAbs (Int.negOfNat j) = j := by
  cases j with
  | zero => rfl
  | succ j => rfl

theorem idv_iff (k : Nat) (x : Int) : IDv (Int.ofNat (k + 1)) x ↔ ZMod.md k (Int.natAbs x) = 0 := by
  constructor
  · intro ⟨c, hc⟩
    apply ZMod.dv_md_zero k
    refine ⟨Int.natAbs c, ?_⟩
    rw [hc]
    cases c with
    | ofNat t => show (k + 1) * t = t * (k + 1); lib_nat
    | negSucc t => show Int.natAbs (Int.negOfNat ((k + 1) * (t + 1))) = (t + 1) * (k + 1); rw [natAbs_negOfNat]; lib_nat
  · intro h
    match ZMod.md_zero_dv k _ h with
    | ⟨c, hc⟩ =>
      cases x with
      | ofNat t => exact ⟨Int.ofNat c, by show Int.ofNat t = Int.ofNat ((k + 1) * c); exact congrArg Int.ofNat (hc.trans (by lib_nat))⟩
      | negSucc t =>
        refine ⟨-Int.ofNat c, ?_⟩
        have e : Int.ofNat (t + 1) = Int.ofNat (k + 1) * Int.ofNat c := congrArg Int.ofNat (hc.trans (by lib_nat))
        show -Int.ofNat (t + 1) = _
        rw [e]; lib_int

def PD (n : Nat) (z : Int × Int) : Prop := gn z = Int.ofNat n ∧ Prim z

theorem pd_iff (n : Nat) (z : Int × Int) :
    (gn z = Int.ofNat n ∧ (ZMod.md 1 (Int.natAbs z.2) = 0 ∧ ZMod.md 3 (Int.natAbs (z.1 + z.2 - 1)) = 0)) ↔ PD n z := by
  constructor
  · intro ⟨h1, h2, h3⟩
    exact ⟨h1, (idv_iff 1 z.2).mpr h2, (idv_iff 3 (z.1 + z.2 - 1)).mpr h3⟩
  · intro ⟨h1, h2, h3⟩
    exact ⟨h1, (idv_iff 1 z.2).mp h2, (idv_iff 3 (z.1 + z.2 - 1)).mp h3⟩

instance (n : Nat) (z : Int × Int) : Decidable (PD n z) := decidable_of_iff _ (pd_iff n z)

theorem zsum {A : Type} : ∀ l : List A, sumK (Cyclo4.cyc4 LibInt.intR) (fun _ => (Cyclo4.cyc4 LibInt.intR).zero) l = (Cyclo4.cyc4 LibInt.intR).zero
  | [] => rfl
  | _ :: l => by show (Cyclo4.cyc4 LibInt.intR).add (Cyclo4.cyc4 LibInt.intR).zero (sumK (Cyclo4.cyc4 LibInt.intR) (fun _ => (Cyclo4.cyc4 LibInt.intR).zero) l) = _; rw [zsum l]; exact (Cyclo4.cyc4 LibInt.intR).zero_add _

def I (n : Nat) (z : Int × Int) : Int × Int := if PD n z then (Cyclo4.cyc4 LibInt.intR).one else (Cyclo4.cyc4 LibInt.intR).zero

/-- c_n = Σ_{α primary, N(α) = n} α. -/
def c (n : Nat) : Int × Int := sumK (Cyclo4.cyc4 LibInt.intR) (fun z => (Cyclo4.cyc4 LibInt.intR).mul (I n z) z) (box n)

theorem I_pos (n : Nat) (z : Int × Int) (h : PD n z) : I n z = (Cyclo4.cyc4 LibInt.intR).one := ite_pos' _ _ h
theorem I_neg (n : Nat) (z : Int × Int) (h : ¬ PD n z) : I n z = (Cyclo4.cyc4 LibInt.intR).zero := ite_neg' _ _ h

/-- **c_{mn} = c_m c_n** for coprime odd m, n. -/
theorem hecke_mult (m n : Nat) (s t km kn : Int) (hst : s * Int.ofNat (m + 1) + t * Int.ofNat (n + 1) = 1)
    (hm : Int.ofNat (m + 1) = 2 * km + 1) (hn : Int.ofNat (n + 1) = 2 * kn + 1) :
    c ((m + 1) * (n + 1)) = (Cyclo4.cyc4 LibInt.intR).mul (c (m + 1)) (c (n + 1)) := by
  have hM0 : Int.ofNat (m + 1) ≠ 0 := fun e => Nat.noConfusion (Int.ofNat.inj e)
  -- product of primaries of norms m, n is primary of norm mn
  have hprod : ∀ α β, PD (m + 1) α → PD (n + 1) β → PD ((m + 1) * (n + 1)) ((Cyclo4.cyc4 LibInt.intR).mul α β) := fun α β ⟨h1, p1⟩ ⟨h2, p2⟩ =>
    ⟨by rw [GaussEuclid.norm_mul, h1, h2]; rfl, prim_mulP _ _ p1 p2⟩
  -- Step A: expand c_m c_n with a δ over γ
  have stepA : (Cyclo4.cyc4 LibInt.intR).mul (c (m + 1)) (c (n + 1))
      = sumK (Cyclo4.cyc4 LibInt.intR) (fun α => sumK (Cyclo4.cyc4 LibInt.intR) (fun β => sumK (Cyclo4.cyc4 LibInt.intR) (fun γ => (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (I (m + 1) α) (I (n + 1) β)) (delta (Cyclo4.cyc4 LibInt.intR) γ ((Cyclo4.cyc4 LibInt.intR).mul α β))) γ) (box ((m + 1) * (n + 1)))) (box (n + 1))) (box (m + 1)) := by
    unfold c; rw [sumK_mul]
    refine sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun α => ?_) _
    rw [mul_sumK]
    refine sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun β => ?_) _
    by_cases hα : PD (m + 1) α
    · by_cases hβ : PD (n + 1) β
      · rw [I_pos _ _ hα, I_pos _ _ hβ]
        have hb := abs_le _ _ (hprod α β hα hβ).1
        have e := pick_box (Cyclo4.cyc4 LibInt.intR) (fun γ => γ) ((Cyclo4.cyc4 LibInt.intR).mul α β) _ hb.1 hb.2
        rw [show sumK (Cyclo4.cyc4 LibInt.intR) (fun γ => (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (Cyclo4.cyc4 LibInt.intR).one (Cyclo4.cyc4 LibInt.intR).one) (delta (Cyclo4.cyc4 LibInt.intR) γ ((Cyclo4.cyc4 LibInt.intR).mul α β))) γ) (box ((m + 1) * (n + 1)))
            = sumK (Cyclo4.cyc4 LibInt.intR) (fun γ => (Cyclo4.cyc4 LibInt.intR).mul (delta (Cyclo4.cyc4 LibInt.intR) γ ((Cyclo4.cyc4 LibInt.intR).mul α β)) γ) (box ((m + 1) * (n + 1))) from sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun γ => by lib_ring) _, e]
        lib_ring
      · rw [I_neg _ _ hβ]
        rw [sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun γ => show (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (I (m + 1) α) (Cyclo4.cyc4 LibInt.intR).zero) (delta (Cyclo4.cyc4 LibInt.intR) γ ((Cyclo4.cyc4 LibInt.intR).mul α β))) γ = (Cyclo4.cyc4 LibInt.intR).zero by lib_ring)]
        rw [zsum]; lib_ring
    · rw [I_neg _ _ hα]
      rw [sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun γ => show (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (Cyclo4.cyc4 LibInt.intR).zero (I (n + 1) β)) (delta (Cyclo4.cyc4 LibInt.intR) γ ((Cyclo4.cyc4 LibInt.intR).mul α β))) γ = (Cyclo4.cyc4 LibInt.intR).zero by lib_ring)]
      rw [zsum]; lib_ring

  rw [stepA]
  -- swap to Σ_γ Σ_α Σ_β
  rw [sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun α => sumK_swap (Cyclo4.cyc4 LibInt.intR) _ _ _)]
  rw [sumK_swap (Cyclo4.cyc4 LibInt.intR)]
  unfold c
  refine sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun γ => ?_) _
  have e1 : sumK (Cyclo4.cyc4 LibInt.intR) (fun α => sumK (Cyclo4.cyc4 LibInt.intR) (fun β => (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (I (m + 1) α) (I (n + 1) β)) (delta (Cyclo4.cyc4 LibInt.intR) γ ((Cyclo4.cyc4 LibInt.intR).mul α β))) γ) (box (n + 1))) (box (m + 1))
      = (Cyclo4.cyc4 LibInt.intR).mul (sumK (Cyclo4.cyc4 LibInt.intR) (fun α => sumK (Cyclo4.cyc4 LibInt.intR) (fun β => (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (I (m + 1) α) (I (n + 1) β)) (delta (Cyclo4.cyc4 LibInt.intR) γ ((Cyclo4.cyc4 LibInt.intR).mul α β))) (box (n + 1))) (box (m + 1))) γ := by
    rw [sumK_mul]; exact sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun α => by rw [sumK_mul]) _
  rw [e1]
  by_cases hγ : PD ((m + 1) * (n + 1)) γ
  · rw [I_pos _ _ hγ]
    match prim_split γ m n s t km kn hγ.1 hst hm hn hγ.2 with
    | ⟨α0, β0, h0, pα0, pβ0, nα0, nβ0⟩ =>
      have pt : ∀ α β, (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (I (m + 1) α) (I (n + 1) β)) (delta (Cyclo4.cyc4 LibInt.intR) γ ((Cyclo4.cyc4 LibInt.intR).mul α β)) = (Cyclo4.cyc4 LibInt.intR).mul (delta (Cyclo4.cyc4 LibInt.intR) α α0) (delta (Cyclo4.cyc4 LibInt.intR) β β0) := by
        intro α β
        by_cases hαβ : PD (m + 1) α ∧ PD (n + 1) β ∧ γ = (Cyclo4.cyc4 LibInt.intR).mul α β
        · match hαβ with
          | ⟨hα, hβ, hg⟩ =>
            have u := uniq_split α β α0 β0 _ _ s t hα.1 nα0 nβ0 hst hM0 hα.2 pα0 (hg.symm.trans h0)
            rw [I_pos _ _ hα, I_pos _ _ hβ, ← u.1, ← u.2]
            unfold delta; rw [ite_pos' _ _ hg, ite_pos' _ _ rfl, ite_pos' _ _ rfl]; lib_ring
        · by_cases he : α = α0 ∧ β = β0
          · exfalso; apply hαβ
            rw [he.1, he.2]; exact ⟨⟨nα0, pα0⟩, ⟨nβ0, pβ0⟩, h0⟩
          · have rhs : (Cyclo4.cyc4 LibInt.intR).mul (delta (Cyclo4.cyc4 LibInt.intR) α α0) (delta (Cyclo4.cyc4 LibInt.intR) β β0) = (Cyclo4.cyc4 LibInt.intR).zero := by
              unfold delta
              by_cases h1 : α = α0
              · rw [ite_neg' _ _ (fun h2 => he ⟨h1, h2⟩), ite_pos' _ _ h1]; lib_ring
              · rw [ite_neg' _ _ h1]; lib_ring
            rw [rhs]
            by_cases hα : PD (m + 1) α
            · by_cases hβ : PD (n + 1) β
              · have hg : ¬ γ = (Cyclo4.cyc4 LibInt.intR).mul α β := fun hg => hαβ ⟨hα, hβ, hg⟩
                unfold delta; rw [ite_neg' _ _ hg]; lib_ring
              · rw [I_neg _ _ hβ]; lib_ring
            · rw [I_neg _ _ hα]; lib_ring
      rw [sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun α => sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun β => pt α β) _)]
      have ba := abs_le α0 _ nα0
      have bb := abs_le β0 _ nβ0
      rw [sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun α => by rw [← mul_sumK, count_box (Cyclo4.cyc4 LibInt.intR) β0 _ bb.1 bb.2])]
      rw [sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun α => show (Cyclo4.cyc4 LibInt.intR).mul (delta (Cyclo4.cyc4 LibInt.intR) α α0) (Cyclo4.cyc4 LibInt.intR).one = (Cyclo4.cyc4 LibInt.intR).mul (delta (Cyclo4.cyc4 LibInt.intR) α α0) (Cyclo4.cyc4 LibInt.intR).one from rfl), ← sumK_mul,
        count_box (Cyclo4.cyc4 LibInt.intR) α0 _ ba.1 ba.2]
      lib_ring
  · rw [I_neg _ _ hγ]
    have pt : ∀ α β, (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (I (m + 1) α) (I (n + 1) β)) (delta (Cyclo4.cyc4 LibInt.intR) γ ((Cyclo4.cyc4 LibInt.intR).mul α β)) = (Cyclo4.cyc4 LibInt.intR).zero := by
      intro α β
      by_cases hα : PD (m + 1) α
      · by_cases hβ : PD (n + 1) β
        · have hg : ¬ γ = (Cyclo4.cyc4 LibInt.intR).mul α β := fun hg => hγ (by rw [hg]; exact hprod α β hα hβ)
          unfold delta; rw [ite_neg' _ _ hg]; lib_ring
        · rw [I_neg _ _ hβ]; lib_ring
      · rw [I_neg _ _ hα]; lib_ring
    rw [sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun α => sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun β => pt α β) _)]
    rw [sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun α => zsum _), zsum]

end HeckeMult

#print axioms HeckeMult.count_zl
#print axioms HeckeMult.sumK_pairs
#print axioms HeckeMult.delta_pair
#print axioms HeckeMult.count_box
#print axioms HeckeMult.pick_box
#print axioms HeckeMult.abs_le
#print axioms HeckeMult.idv_iff
#print axioms HeckeMult.pd_iff
#print axioms HeckeMult.c
#print axioms HeckeMult.hecke_mult
