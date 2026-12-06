/-
  lang/DilP — T51 / G4 (b2), step (E1a-0c): **q ↦ q² commutes with 1, −, powers, (Q; Q)_n and sends q to q²**
  (DilT.dl : R[q]/(q^M) → R[q]/(q^(2M))).
    dl_one, dl_neg, dl_pw, dl_pp     dl is a ring map, so dl (Q; Q)_n = (dl Q; dl Q)_n
    dl_qe                            dl q = q²
  With DilT.dl_mul: dl (q·(q; q)²_n·(q¹¹; q¹¹)²_n) = q²·(q²; q²)²_n·(q²²; q²²)²_n, i.e. f(q²) = g(q)².
  Lean 4 core only, proofs by hand, no axioms.
-/
import W1.lang.DilT
import W1.lang.QBinom3

namespace DilP

open GLnLocal Trunc DilQ DilT

variable {R : Type} (K : DetChain.CRing R) (M : Nat)

theorem neg_zero : K.neg K.zero = K.zero := (DetChain.neg_unique K _ _ (K.zero_add K.zero)).symm

theorem dl_one : dl K M (TR K M).one = (TR K (2 * M)).one := by
  apply tup_ext K (2 * M)
  intro k hk
  rw [nth_dl K M _ k hk]
  show dil K (nth K M (tab M (delta K))) k = nth K (2 * M) (tab (2 * M) (delta K)) k
  rw [nth_tab K (2 * M) _ k hk]
  obtain ⟨j, hj | hj⟩ := par k
  · subst hj
    rw [dil_even K j, nth_tab K M _ j (half_lt j M hk)]
    cases j <;> rfl
  · subst hj
    rw [dil_odd K j]
    rfl

theorem dl_neg (a : Tup R M) : dl K M ((TR K M).neg a) = (TR K (2 * M)).neg (dl K M a) := by
  apply tup_ext K (2 * M)
  intro k hk
  rw [nth_dl K M _ k hk]
  show dil K (nth K M (tab M (fun i => K.neg (nth K M a i)))) k = nth K (2 * M) (tab (2 * M) (fun i => K.neg (nth K (2 * M) (dl K M a) i))) k
  rw [nth_tab K (2 * M) _ k hk, nth_dl K M a k hk]
  obtain ⟨j, hj | hj⟩ := par k
  · subst hj
    rw [dil_even K j, dil_even K j, nth_tab K M _ j (half_lt j M hk)]
  · subst hj
    rw [dil_odd K j, dil_odd K j, neg_zero K]

theorem dl_pw (a : Tup R M) : ∀ n, dl K M (Frobenius.pw (TR K M) a n) = Frobenius.pw (TR K (2 * M)) (dl K M a) n
  | 0 => dl_one K M
  | n + 1 => by
    show dl K M ((TR K M).mul (Frobenius.pw (TR K M) a n) a) = (TR K (2 * M)).mul (Frobenius.pw (TR K (2 * M)) (dl K M a) n) (dl K M a)
    rw [dl_mul K M, dl_pw a n]

/-- **dl (Q; Q)_n = (dl Q; dl Q)_n.** -/
theorem dl_pp (Q : Tup R M) : ∀ n, dl K M (QBinom.pp (TR K M) Q n) = QBinom.pp (TR K (2 * M)) (dl K M Q) n
  | 0 => dl_one K M
  | n + 1 => by
    show dl K M ((TR K M).mul (QBinom.pp (TR K M) Q n) ((TR K M).add (TR K M).one ((TR K M).neg (Frobenius.pw (TR K M) Q (n + 1))))) =
      (TR K (2 * M)).mul (QBinom.pp (TR K (2 * M)) (dl K M Q) n)
        ((TR K (2 * M)).add (TR K (2 * M)).one ((TR K (2 * M)).neg (Frobenius.pw (TR K (2 * M)) (dl K M Q) (n + 1))))
    rw [dl_mul K M, dl_add K M, dl_one K M, dl_neg K M, dl_pw K M, dl_pp Q n]

/-- **dl q = q².** -/
theorem dl_qe : dl K M (Trunc.qe K M) = Frobenius.pw (TR K (2 * M)) (Trunc.qe K (2 * M)) 2 := by
  apply tup_ext K (2 * M)
  intro k hk
  rw [nth_dl K M _ k hk, Trunc.nth_pw K (2 * M) 2 k hk]
  obtain ⟨j, hj | hj⟩ := par k
  · subst hj
    rw [dil_even K j]
    show nth K M (tab M (Trunc.qs K)) j = _
    rw [nth_tab K M _ j (half_lt j M hk)]
    cases j with
    | zero => rfl
    | succ j => cases j <;> rfl
  · subst hj
    rw [dil_odd K j]
    cases j <;> rfl

end DilP

#print axioms DilP.neg_zero
#print axioms DilP.dl_one
#print axioms DilP.dl_neg
#print axioms DilP.dl_pw
#print axioms DilP.dl_pp
#print axioms DilP.dl_qe
