/-
  lang/FinPowerSum — T43, cycle 96: power sums over any finite field of the interface.

  For an FF of order q = 2h + 1, sums with values in the field itself:
    compK           the element list is complete over K (from the integer count)
    sum_one_K       Σ_x 1 = q·1
    char_q          q·1 = 0                                  (Σ (x + 1) = Σ x: the shift is a bijection)
    ps_zero_ff      Σ_x x^e = 0 for 1 ≤ e ≤ q − 2            (x ↦ g x with g^e ≠ 1: root bound)
    ps_top_ff       Σ_x x^(q−1) = −1                          (Fermat on the q − 1 units)
  The input of the Hasse invariant over every 𝔽_q (𝔽_{p²} included): Σ_x f(x)^h ≡ −(coefficient of x^(q−1)).

  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import W1.lang.FinCyclic
import W1.lang.IntCast
import W1.lang.FinMoment

namespace FinPowerSum

open FTAChain YMChain FiniteRecChain FinField FinList LibRing

variable {R : Type} [DecidableEq R] (F : FF R)

theorem delta_count (z : R) : ∀ l : List R, sumK F.K (fun y => delta F.K y z) l = castN F.K (cnt z l)
  | [] => rfl
  | a :: l => by
    show F.K.add (delta F.K a z) (sumK F.K (fun y => delta F.K y z) l) = castN F.K ((if a = z then 1 else 0) + cnt z l)
    rw [delta_count z l, IntCast.castN_add]
    by_cases e : a = z
    · rw [show delta F.K a z = F.K.one from ite_pos' _ _ e, ite_pos' _ _ e]
      show _ = F.K.add (F.K.add F.K.one F.K.zero) _
      rw [DetChain.add_zero']
    · rw [show delta F.K a z = F.K.zero from ite_neg' _ _ e, ite_neg' _ _ e]
      rfl

theorem compK : Complete F.K F.els := fun z => by
  rw [delta_count F z]
  rw [show cnt z F.els = 1 from Int.ofNat.inj ((cnt_int z F.els).symm.trans (F.comp z))]
  show F.K.add F.K.one F.K.zero = F.K.one
  exact DetChain.add_zero' F.K _

theorem sum_one_K : ∀ l : List R, sumK F.K (fun _ => F.K.one) l = castN F.K l.length
  | [] => rfl
  | _ :: l => by
    show F.K.add F.K.one (sumK F.K (fun _ => F.K.one) l) = F.K.add F.K.one (castN F.K l.length)
    rw [sum_one_K l]

/-- **q · 1 = 0.** -/
theorem char_q : castN F.K (2 * F.h + 1) = F.K.zero := by
  have hre := reindex F.K F.els (compK F) (fun x => F.K.add x F.K.one) (fun x => F.K.add x (F.K.neg F.K.one))
    (fun x => by lib_ring) (fun x => by lib_ring) (fun x => x)
  have e : sumK F.K (fun x => F.K.add x F.K.one) F.els = F.K.add (sumK F.K (fun x => x) F.els) (sumK F.K (fun _ => F.K.one) F.els) :=
    sumK_add F.K _ _ _
  rw [e, sum_one_K, len_els F] at hre
  have := congrArg (fun z => F.K.add z (F.K.neg (sumK F.K (fun x => x) F.els))) hre
  rw [show F.K.add (F.K.add (sumK F.K (fun x => x) F.els) (castN F.K (2 * F.h + 1))) (F.K.neg (sumK F.K (fun x => x) F.els))
      = castN F.K (2 * F.h + 1) by lib_ring, F.K.add_neg] at this
  exact this

theorem ps_zero_ff (k : Nat) (hk : k + 1 + 1 ≤ 2 * F.h) :
    sumK F.K (fun x => Frobenius.pw F.K x (k + 1)) F.els = F.K.zero := by
  match FinCyclic.exists_nonroot_ff F k hk with
  | ⟨g, hg0, hg⟩ =>
    have hre := reindex F.K F.els (compK F) (F.K.mul g) (F.K.mul (F.iv g))
      (fun x => by rw [← F.K.mul_assoc, F.iv_mul g hg0, F.K.one_mul])
      (fun y => by rw [← F.K.mul_assoc, F.K.mul_comm g, F.iv_mul g hg0, F.K.one_mul])
      (fun x => Frobenius.pw F.K x (k + 1))
    have e : sumK F.K (fun x => Frobenius.pw F.K (F.K.mul g x) (k + 1)) F.els
        = F.K.mul (Frobenius.pw F.K g (k + 1)) (sumK F.K (fun x => Frobenius.pw F.K x (k + 1)) F.els) := by
      rw [mul_sumK]
      exact sumK_ext _ _ _ (fun x => Frobenius.pw_mul _ g x (k + 1)) _
    rw [e] at hre
    have e2 : F.K.mul (F.K.add (Frobenius.pw F.K g (k + 1)) (F.K.neg F.K.one)) (sumK F.K (fun x => Frobenius.pw F.K x (k + 1)) F.els)
        = F.K.zero := by
      rw [DetChain.right_distrib, hre, DetChain.neg_mul_left, F.K.one_mul, F.K.add_neg]
    cases F.nozd _ _ e2 with
    | inl h => exact absurd (FinMoment.eq_of_sub_zero F _ _ h) hg
    | inr h => exact h

/-- **Σ_x x^(q−1) = −1.** -/
theorem ps_top_ff : sumK F.K (fun x => Frobenius.pw F.K x (2 * F.h)) F.els = F.K.neg F.K.one := by
  have hpos := FinCyclic.h_pos F
  have pt : ∀ x, Frobenius.pw F.K x (2 * F.h) = F.K.add F.K.one (F.K.neg (delta F.K x F.K.zero)) := fun x => by
    by_cases hx : x = F.K.zero
    · rw [show delta F.K x F.K.zero = F.K.one from ite_pos' _ _ hx, F.K.add_neg, hx]
      cases hh : 2 * F.h with
      | zero =>
        have h2 : 2 * 1 ≤ 2 * F.h := Nat.mul_le_mul_left 2 hpos
        rw [hh] at h2; exact absurd h2 (Nat.not_succ_le_zero 1)
      | succ r => exact HasseCM.pw_zero_succ F.K r
    · rw [show delta F.K x F.K.zero = F.K.zero from ite_neg' _ _ hx, FinCyclic.fermat_ff F x hx]
      lib_ring
  rw [sumK_ext F.K _ _ pt, sumK_add, sum_one_K, len_els F, char_q, F.K.zero_add]
  have := compK F F.K.zero
  rw [show sumK F.K (fun x => F.K.neg (delta F.K x F.K.zero)) F.els = F.K.neg (sumK F.K (fun x => delta F.K x F.K.zero) F.els)
    from CMInert.sum_neg_fun F.K _ _, this]

end FinPowerSum

#print axioms FinPowerSum.delta_count
#print axioms FinPowerSum.compK
#print axioms FinPowerSum.sum_one_K
#print axioms FinPowerSum.char_q
#print axioms FinPowerSum.ps_zero_ff
#print axioms FinPowerSum.ps_top_ff
