/-
  lang/Eisen — T43, cycle 37 (GL1 for ℚ(√−3) = ℚ(ζ₃)): −3 is a square mod p ⇔ p ≡ 1 (mod 3).

  p = J + 2 prime, p > 3, ℤ/p = ring (J + 1), 3 = 1 + 1 + 1.
    cube_factor     y³ − 1 = (y − 1)(y² + y + 1)
    split_neg3      3 | p − 1 ⇒ ∃ z, z² = −3          (ζ₃ ∈ 𝔽_p by CycloSplit, z = 2ζ₃ + 1)
    inert_neg3      z² = −3 ⇒ 3 | p − 1               (y = (z − 1)/2 has y² + y + 1 = 0, so order 3)
    neg3_iff        the equivalence
  The splitting of p in ℤ[ω] (Eisenstein integers) is the Dirichlet character mod 3 — the Hecke-character input of
  the CM forms of discriminant −3 (y² = x³ + 1, y² = x³ − 432 …), as GaussSplit was for ℤ[i].

  Lean 4 core only, proofs by hand (lib_ring from lib_shared for ring identities), no axioms.
-/
import W1.lang.CycloSplit
import W1.lib.RingTac

namespace Eisen

open FTAChain ZMod

variable (J : Nat)

def three : Zp (J + 1) := (ring (J + 1)).add (ring (J + 1)).one ((ring (J + 1)).add (ring (J + 1)).one (ring (J + 1)).one)

theorem cube_factor (y : Zp (J + 1)) :
    (ring (J + 1)).mul ((ring (J + 1)).add y ((ring (J + 1)).neg (ring (J + 1)).one)) ((ring (J + 1)).add ((ring (J + 1)).add ((ring (J + 1)).mul y y) y) (ring (J + 1)).one)
      = (ring (J + 1)).add ((ring (J + 1)).mul ((ring (J + 1)).mul y y) y) ((ring (J + 1)).neg (ring (J + 1)).one) := by lib_ring

theorem pw3 (y : Zp (J + 1)) : Frobenius.pw (ring (J + 1)) y 3 = (ring (J + 1)).mul ((ring (J + 1)).mul y y) y := by
  show (ring (J + 1)).mul ((ring (J + 1)).mul ((ring (J + 1)).mul (ring (J + 1)).one y) y) y = _
  rw [(ring (J + 1)).one_mul]

theorem eq_of_sub_zero (a b : Zp (J + 1)) (h : (ring (J + 1)).add a ((ring (J + 1)).neg b) = (ring (J + 1)).zero) : a = b := by
  have := congrArg (fun z => (ring (J + 1)).add z b) h
  have e : (ring (J + 1)).add ((ring (J + 1)).add a ((ring (J + 1)).neg b)) b = a := by
    rw [(ring (J + 1)).add_assoc, DetChain.add_neg', DetChain.add_zero']
  rw [← e]
  exact this.trans ((ring (J + 1)).zero_add b)

theorem lt3 (h3 : 2 ≤ J) (a : Nat) (ha : a ≤ 3) : a < J + 1 + 1 :=
  Nat.lt_succ_of_le (Nat.le_trans ha (Nat.succ_le_succ h3))

theorem three_val (h3 : 2 ≤ J) : (three J).val = 3 := by
  show md (J + 1) (md (J + 1) 1 + md (J + 1) (md (J + 1) 1 + md (J + 1) 1)) = 3
  have h1 : md (J + 1) 1 = 1 := md_small _ 1 (lt3 J h3 1 (Nat.le_succ_of_le (Nat.le_succ 1)))
  have h2 : md (J + 1) 2 = 2 := md_small _ 2 (lt3 J h3 2 (Nat.le_succ 2))
  rw [h1, h2]
  exact md_small _ 3 (lt3 J h3 3 (Nat.le_refl 3))

theorem three_ne_zero (h3 : 2 ≤ J) : three J ≠ (ring (J + 1)).zero := fun e => by
  have := congrArg Subtype.val e
  rw [three_val J h3] at this
  exact Nat.noConfusion this

theorem two_ne_zero' (h3 : 2 ≤ J) : (ring (J + 1)).add (ring (J + 1)).one (ring (J + 1)).one ≠ (ring (J + 1)).zero := fun e => by
  have := congrArg Subtype.val e
  have h1 : md (J + 1) 1 = 1 := md_small _ 1 (lt3 J h3 1 (Nat.le_succ_of_le (Nat.le_succ 1)))
  have v : ((ring (J + 1)).add (ring (J + 1)).one (ring (J + 1)).one).val = 2 := by
    show md (J + 1) (md (J + 1) 1 + md (J + 1) 1) = 2
    rw [h1]
    exact md_small _ 2 (lt3 J h3 2 (Nat.le_succ 2))
  rw [v] at this
  exact Nat.noConfusion this

theorem prime3 : ∀ d, Dv d (1 + 2) → d = 1 ∨ d = 1 + 2
  | 0, ⟨q, e⟩ => absurd (e.trans (Nat.mul_zero q)) (fun e' => Nat.noConfusion e')
  | 1, _ => Or.inl rfl
  | 2, ⟨q, e⟩ => by
    exfalso
    cases q with
    | zero => exact Nat.noConfusion e
    | succ q =>
      cases q with
      | zero => exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj e))
      | succ q =>
        have a : 2 * 2 ≤ (q + 1 + 1) * 2 := Nat.mul_le_mul_right 2 (Nat.le_add_left 2 q)
        exact Nat.not_succ_le_self 3 (Nat.le_trans a (Nat.le_of_eq e.symm))
  | 3, _ => Or.inr rfl
  | d + 4, ⟨q, e⟩ => by
    exfalso
    cases q with
    | zero => exact Nat.noConfusion (e.trans (Nat.zero_mul _))
    | succ q =>
      have a : d + 4 ≤ (q + 1) * (d + 4) := by rw [Nat.succ_mul]; exact Nat.le_add_left _ _
      have this : d + 4 ≤ 3 := Nat.le_trans a (Nat.le_of_eq e.symm)
      exact Nat.not_succ_le_self 3 (Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le d))))) this)

/-- **Split**: 3 | p − 1 ⇒ −3 is a square. -/
theorem split_neg3 (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (hd : Dv (1 + 2) (J + 1)) :
    ∃ z : Zp (J + 1), (ring (J + 1)).mul z z = (ring (J + 1)).neg (three J) := by
  match CycloSplit.split_of_dvd J hpr 1 hd with
  | ⟨y, hy1, hy3⟩ =>
    have hc := cube_factor J y
    rw [← pw3, hy3, (ring (J + 1)).add_neg] at hc
    cases nozd J hpr _ _ hc with
    | inl h => exact absurd (eq_of_sub_zero J y (ring (J + 1)).one h) hy1
    | inr h =>
      refine ⟨(ring (J + 1)).add ((ring (J + 1)).add y y) (ring (J + 1)).one, ?_⟩
      apply DetChain.neg_unique
      have e : (ring (J + 1)).add ((ring (J + 1)).mul ((ring (J + 1)).add ((ring (J + 1)).add y y) (ring (J + 1)).one) ((ring (J + 1)).add ((ring (J + 1)).add y y) (ring (J + 1)).one)) (three J)
          = (ring (J + 1)).mul ((ring (J + 1)).add ((ring (J + 1)).add (ring (J + 1)).one (ring (J + 1)).one) ((ring (J + 1)).add (ring (J + 1)).one (ring (J + 1)).one)) ((ring (J + 1)).add ((ring (J + 1)).add ((ring (J + 1)).mul y y) y) (ring (J + 1)).one) := by
        unfold three; lib_ring
      rw [e, h, DetChain.mul_zero]

/-- **Inert direction**: −3 a square ⇒ 3 | p − 1. -/
theorem inert_neg3 (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (h3 : 2 ≤ J) (z : Zp (J + 1))
    (hz : (ring (J + 1)).mul z z = (ring (J + 1)).neg (three J)) : Dv (1 + 2) (J + 1) := by
  have h2 := two_ne_zero' J h3
  let w := Frobenius.pw (ring (J + 1)) ((ring (J + 1)).add (ring (J + 1)).one (ring (J + 1)).one) J
  have hw : (ring (J + 1)).mul w ((ring (J + 1)).add (ring (J + 1)).one (ring (J + 1)).one) = (ring (J + 1)).one := inv_exists J hpr _ h2
  let u := (ring (J + 1)).add z ((ring (J + 1)).neg (ring (J + 1)).one)
  let y := (ring (J + 1)).mul u w
  -- u² + 2u + 4 = z² + 3 = 0
  have hu : (ring (J + 1)).add ((ring (J + 1)).add ((ring (J + 1)).mul u u) ((ring (J + 1)).mul ((ring (J + 1)).add (ring (J + 1)).one (ring (J + 1)).one) u)) ((ring (J + 1)).add ((ring (J + 1)).add (ring (J + 1)).one (ring (J + 1)).one) ((ring (J + 1)).add (ring (J + 1)).one (ring (J + 1)).one))
      = (ring (J + 1)).zero := by
    have e : (ring (J + 1)).add ((ring (J + 1)).add ((ring (J + 1)).mul u u) ((ring (J + 1)).mul ((ring (J + 1)).add (ring (J + 1)).one (ring (J + 1)).one) u)) ((ring (J + 1)).add ((ring (J + 1)).add (ring (J + 1)).one (ring (J + 1)).one) ((ring (J + 1)).add (ring (J + 1)).one (ring (J + 1)).one))
        = (ring (J + 1)).add ((ring (J + 1)).mul z z) (three J) := by
      show (ring (J + 1)).add ((ring (J + 1)).add ((ring (J + 1)).mul ((ring (J + 1)).add z ((ring (J + 1)).neg (ring (J + 1)).one)) ((ring (J + 1)).add z ((ring (J + 1)).neg (ring (J + 1)).one)))
        ((ring (J + 1)).mul ((ring (J + 1)).add (ring (J + 1)).one (ring (J + 1)).one) ((ring (J + 1)).add z ((ring (J + 1)).neg (ring (J + 1)).one)))) ((ring (J + 1)).add ((ring (J + 1)).add (ring (J + 1)).one (ring (J + 1)).one) ((ring (J + 1)).add (ring (J + 1)).one (ring (J + 1)).one)) = _
      unfold three; lib_ring
    rw [e, hz, DetChain.add_neg']
  -- y² + y + 1 = w² (u² + 2u + 4)
  have hy0 : (ring (J + 1)).add ((ring (J + 1)).add ((ring (J + 1)).mul y y) y) (ring (J + 1)).one = (ring (J + 1)).zero := by
    have e : (ring (J + 1)).mul ((ring (J + 1)).mul w w) ((ring (J + 1)).add ((ring (J + 1)).add ((ring (J + 1)).mul u u) ((ring (J + 1)).mul ((ring (J + 1)).add (ring (J + 1)).one (ring (J + 1)).one) u))
          ((ring (J + 1)).add ((ring (J + 1)).add (ring (J + 1)).one (ring (J + 1)).one) ((ring (J + 1)).add (ring (J + 1)).one (ring (J + 1)).one)))
        = (ring (J + 1)).add ((ring (J + 1)).add ((ring (J + 1)).mul ((ring (J + 1)).mul u w) ((ring (J + 1)).mul u w)) ((ring (J + 1)).mul ((ring (J + 1)).mul u w) ((ring (J + 1)).mul w ((ring (J + 1)).add (ring (J + 1)).one (ring (J + 1)).one))))
            ((ring (J + 1)).mul ((ring (J + 1)).mul w ((ring (J + 1)).add (ring (J + 1)).one (ring (J + 1)).one)) ((ring (J + 1)).mul w ((ring (J + 1)).add (ring (J + 1)).one (ring (J + 1)).one))) := by lib_ring
    rw [hu, DetChain.mul_zero, hw, (ring (J + 1)).mul_comm ((ring (J + 1)).mul u w) (ring (J + 1)).one, (ring (J + 1)).one_mul, (ring (J + 1)).one_mul] at e
    exact e.symm
  have hy1 : y ≠ (ring (J + 1)).one := fun e => by
    rw [e] at hy0
    apply three_ne_zero J h3
    have : (ring (J + 1)).add ((ring (J + 1)).add ((ring (J + 1)).mul (ring (J + 1)).one (ring (J + 1)).one) (ring (J + 1)).one) (ring (J + 1)).one = three J := by unfold three; lib_ring
    rw [← this]; exact hy0
  have hy3 : Frobenius.pw (ring (J + 1)) y (1 + 2) = (ring (J + 1)).one := by
    rw [pw3]
    apply eq_of_sub_zero
    rw [← cube_factor, hy0, DetChain.mul_zero]
  exact CycloSplit.dvd_of_split J hpr 1 prime3 y hy1 hy3

/-- **−3 is a square mod p ⇔ p ≡ 1 (mod 3)** (p > 3). -/
theorem neg3_iff (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (h3 : 2 ≤ J) :
    (∃ z : Zp (J + 1), (ring (J + 1)).mul z z = (ring (J + 1)).neg (three J)) ↔ Dv (1 + 2) (J + 1) :=
  ⟨fun ⟨z, hz⟩ => inert_neg3 J hpr h3 z hz, split_neg3 J hpr⟩

end Eisen

#print axioms Eisen.cube_factor
#print axioms Eisen.pw3
#print axioms Eisen.eq_of_sub_zero
#print axioms Eisen.lt3
#print axioms Eisen.three_val
#print axioms Eisen.three_ne_zero
#print axioms Eisen.two_ne_zero'
#print axioms Eisen.prime3
#print axioms Eisen.split_neg3
#print axioms Eisen.inert_neg3
#print axioms Eisen.neg3_iff
