/-
  lang/Fq2Inst — T43, cycle 90: 𝔽_{p²} = 𝔽_p[√n] as an instance of FinField.FF for every odd prime p.

  p = 2k + 3, n any non-residue (n^(k+1) = −1), q = p², h = (2k + 4)(k + 1).
    nonroot_gen   in a ring without zero divisors whose elements are listed once each (q = 2h + 1 of them),
                  some unit has x^(k+1) ≠ 1 whenever k + 2 ≤ 2h      (root bound; no FF structure needed)
    ffq           the FF structure: pairs (Fp2), inverses and Euler (Fq2), square roots (Fq2Sqrt), a non-residue
                  (nonroot_gen at k + 1 = h)
  Unlike Fp2Inst (p ≡ 3 mod 4 only) this covers every odd prime: every character-sum theorem for FF holds over every 𝔽_{p²}.

  Lean 4 core only, proofs by hand (lib_nat), no axioms.
-/
import W1.lang.Fq2Sqrt
import W1.lang.FinCyclic

namespace Fq2Inst

open FTAChain ZMod YMChain FiniteRecChain Quad Fp2 Fq2 FinList

theorem nonroot_gen {R : Type} [DecidableEq R] (K : DetChain.CRing R) (hK : DetChain.NoZD K) (els : List R)
    (comp : Complete LibInt.intR els) (h : Nat) (card : sumK LibInt.intR (fun _ => (1 : Int)) els = Int.ofNat (2 * h + 1))
    (k : Nat) (hk : k + 1 + 1 ≤ 2 * h) : ∃ g, g ≠ K.zero ∧ Frobenius.pw K g (k + 1) ≠ K.one := by
  have hlen : els.length = 2 * h + 1 := Int.ofNat.inj ((len_int els).symm.trans card)
  have hc1 : cnt K.zero els = 1 := Int.ofNat.inj ((cnt_int K.zero els).symm.trans (comp K.zero))
  have hl := len_nzL K.zero els
  rw [hc1, hlen] at hl
  have hlen' : (nzL K.zero els).length = 2 * h := Nat.succ.inj hl
  have hd := dist_nzL K.zero els (dist_of_complete els comp)
  have hfind : ∀ l : List R, (∃ g, memL g l ∧ Frobenius.pw K g (k + 1) ≠ K.one) ∨ (∀ g, memL g l → Frobenius.pw K g (k + 1) = K.one) := by
    intro l
    induction l with
    | nil => exact Or.inr (fun _ h => False.elim h)
    | cons a l ih =>
      by_cases ha : Frobenius.pw K a (k + 1) = K.one
      · cases ih with
        | inl h => match h with | ⟨g, hg, e⟩ => exact Or.inl ⟨g, Or.inr hg, e⟩
        | inr h => exact Or.inr (fun g hg => by cases hg with
            | inl e => rw [e]; exact ha
            | inr e => exact h g e)
      · exact Or.inl ⟨a, Or.inl rfl, ha⟩
  cases hfind (nzL K.zero els) with
  | inl hh => match hh with | ⟨g, hg, e⟩ => exact ⟨g, (mem_nzL K.zero g els hg).2, e⟩
  | inr hh =>
    exfalso
    have one_ne : K.one ≠ K.zero := fun e => by
      have : ∀ x, x = K.zero := fun x => by rw [← K.one_mul x, e, DetChain.zero_mul']
      -- then every element equals zero, so els has at most one distinct element
      have h2 : 2 ≤ 2 * h := Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k))) hk
      match hn : nzL K.zero els with
      | [] => rw [hn] at hlen'; rw [← hlen'] at h2; exact Nat.not_succ_le_zero 1 h2
      | a :: _ => exact (mem_nzL K.zero a els (by rw [hn]; exact Or.inl rfl)).2 (this a)
    have := RootBound.root_bound K hK (k + 1) K.one (EulerHard.binomL.zerosThen K k)
      one_ne (EulerHard.len_zerosThen _ k) _ hd
      (fun r hr => by
        show RootBound.evH K r (EulerHard.binomL K k) = _
        rw [EulerHard.ev_binom, hh r hr, K.add_neg])
    rw [hlen'] at this
    exact Nat.not_succ_le_self _ (Nat.le_trans hk this)

theorem h_form (k : Nat) : (2 * k + 1 + 1 + 1 + 1) * (k + 1) = (2 * k * k + 6 * k + 3) + 1 := by lib_nat

/-- **𝔽_{p²} = 𝔽_p[√n] for every odd prime p.** -/
def ffq (k : Nat) (hpr : ∀ d, Dv d (2 * k + 1 + 1 + 1) → d = 1 ∨ d = 2 * k + 1 + 1 + 1) (n : Zp (2 * k + 1 + 1))
    (hn : Frobenius.pw (ring (2 * k + 1 + 1)) n (k + 1) = (ring (2 * k + 1 + 1)).neg (ring (2 * k + 1 + 1)).one) :
    FinField.FF (Zp (2 * k + 1 + 1) × Zp (2 * k + 1 + 1)) where
  K := G2 (2 * k + 1) n
  els := pairs (2 * k + 1)
  comp := comp_pairs (2 * k + 1)
  h := (2 * k + 1 + 1 + 1 + 1) * (k + 1)
  card := by
    rw [card_pairs]
    show Int.ofNat ((2 * k + 1 + 1 + 1) * (2 * k + 1 + 1 + 1)) = Int.ofNat (2 * ((2 * k + 1 + 1 + 1 + 1) * (k + 1)) + 1)
    rw [show (2 * k + 1 + 1 + 1) * (2 * k + 1 + 1 + 1) = 2 * ((2 * k + 1 + 1 + 1 + 1) * (k + 1)) + 1 by lib_nat]
  nozd := Fq2.nozd (2 * k + 1) n (k + 1) hpr (by lib_nat) (Nat.le_add_left 1 _) hn
  inv := fun x hx => ⟨Fq2.iv (2 * k + 1) n x, by
    rw [(G2 (2 * k + 1) n).mul_comm]; exact iv_mul (2 * k + 1) n (k + 1) hpr (by lib_nat) (Nat.le_add_left 1 _) hn x hx⟩
  euler_pm := fun x hx => Fq2.euler_pm (2 * k + 1) n (k + 1) hpr (by lib_nat) (Nat.le_add_left 1 _) hn x hx
  euler_sq := fun y hy => Fq2.euler_sq (2 * k + 1) n (k + 1) hpr (by lib_nat) (Nat.le_add_left 1 _) hn y hy
  euler_hard := fun x hx => Fq2Sqrt.fq_sqrt k n hpr hn x hx
  ne_pm := fun e => QChar.ne_pm k (congrArg Prod.fst e)
  nonres := by
    have := nonroot_gen (G2 (2 * k + 1) n) (Fq2.nozd (2 * k + 1) n (k + 1) hpr (by lib_nat) (Nat.le_add_left 1 _) hn)
      (pairs (2 * k + 1)) (comp_pairs (2 * k + 1)) ((2 * k + 1 + 1 + 1 + 1) * (k + 1)) (by
        rw [card_pairs]
        show Int.ofNat ((2 * k + 1 + 1 + 1) * (2 * k + 1 + 1 + 1)) = Int.ofNat (2 * ((2 * k + 1 + 1 + 1 + 1) * (k + 1)) + 1)
        rw [show (2 * k + 1 + 1 + 1) * (2 * k + 1 + 1 + 1) = 2 * ((2 * k + 1 + 1 + 1 + 1) * (k + 1)) + 1 by lib_nat])
      (2 * k * k + 6 * k + 3) (Nat.le.intro (k := 2 * k * k + 6 * k + 3) (by lib_nat))
    rw [← h_form] at this
    exact this
  iv := Fq2.iv (2 * k + 1) n
  iv_mul := fun x hx => iv_mul (2 * k + 1) n (k + 1) hpr (by lib_nat) (Nat.le_add_left 1 _) hn x hx
  iv_zero := iv_zero (2 * k + 1) n
  iv_hom := iv_hom (2 * k + 1) n

end Fq2Inst

#print axioms Fq2Inst.nonroot_gen
#print axioms Fq2Inst.h_form
#print axioms Fq2Inst.ffq
