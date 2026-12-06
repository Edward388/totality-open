/-
  lang/QBinom3 — T47, cycle 547: [n; k]_Q·(Q; Q)_k·(Q; Q)_(n−k) = (Q; Q)_n in any commutative ring.

    pp Q n       (Q; Q)_n = ∏_{i=1}^{n} (1 − Q^i)
    gb_self      [n; n] = 1
    gb_pp        k ≤ n ⇒ [n; k]·(Q; Q)_k·(Q; Q)_(n−k) = (Q; Q)_n
  With Q nilpotent ((Q; Q)_n constant for n ≥ T) this gives [n; k]·P = 1 for k, n − k ≥ T: the N → ∞ step of the triple product.
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import W1.lang.FinJTP2

namespace QBinom

open FTAChain

variable {R : Type} (K : DetChain.CRing R) (Q : R)

def pp : Nat → R
  | 0 => K.one
  | n + 1 => K.mul (pp n) (K.add K.one (K.neg (Frobenius.pw K Q (n + 1))))

theorem gb_self : ∀ n, gb K Q n n = K.one
  | 0 => rfl
  | n + 1 => by
    show K.add (gb K Q n (n + 1)) (K.mul (Frobenius.pw K Q (n - n)) (gb K Q n n)) = K.one
    rw [gb_big K Q n (n + 1) (Nat.lt_succ_self n), gb_self n, show n - n = 0 from (sub_add_r n 0)]
    show K.add K.zero (K.mul K.one K.one) = K.one; lib_ring

theorem gb_pp : ∀ n k, k ≤ n → K.mul (K.mul (gb K Q n k) (pp K Q k)) (pp K Q (n - k)) = pp K Q n
  | n, 0, _ => by rw [gb_zero]; show K.mul (K.mul K.one K.one) (pp K Q n) = _; lib_ring
  | 0, k + 1, h => absurd h (Nat.not_succ_le_zero k)
  | n + 1, k + 1, h => by
    show K.mul (K.mul (K.add (gb K Q n (k + 1)) (K.mul (Frobenius.pw K Q (n - k)) (gb K Q n k)))
      (K.mul (pp K Q k) (K.add K.one (K.neg (Frobenius.pw K Q (k + 1)))))) (pp K Q (n + 1 - (k + 1))) =
      K.mul (pp K Q n) (K.add K.one (K.neg (Frobenius.pw K Q (n + 1))))
    rw [LibInt.nsub_succ_succ]
    have hkn : k ≤ n := Nat.le_of_succ_le_succ h
    have i0 := gb_pp n k hkn
    cases Nat.lt_or_ge k n with
    | inl hl =>
      obtain ⟨d, hd1, hd2⟩ := sub_succ_le n k hl
      have hd3 : n - (k + 1) = d := by
        rw [hd2, show d + 1 + k = (d + k) + 1 by lib_nat, LibInt.nsub_succ_succ, sub_add_l' d k]
      have i1 := gb_pp n (k + 1) hl
      rw [hd3] at i1
      rw [hd1] at i0 ⊢
      have epp : pp K Q (d + 1) = K.mul (pp K Q d) (K.add K.one (K.neg (Frobenius.pw K Q (d + 1)))) := rfl
      have ek : Frobenius.pw K Q (k + 1) = K.mul (Frobenius.pw K Q k) Q := rfl
      have ed : Frobenius.pw K Q (d + 1) = K.mul (Frobenius.pw K Q d) Q := rfl
      have en : Frobenius.pw K Q (n + 1) = K.mul (K.mul (Frobenius.pw K Q d) (Frobenius.pw K Q k)) (Frobenius.pw K Q (1 + 1)) := by
        rw [hd2, show d + 1 + k + 1 = (d + k) + (1 + 1) by lib_nat, HasseCM.pw_add', HasseCM.pw_add']
      have epk1 : pp K Q (k + 1) = K.mul (pp K Q k) (K.add K.one (K.neg (Frobenius.pw K Q (k + 1)))) := rfl
      rw [epk1] at i1
      rw [epp] at i0 ⊢
      rw [en, show Frobenius.pw K Q (1 + 1) = K.mul (K.mul K.one Q) Q from rfl]
      rw [ek] at i1 ⊢
      rw [ed] at i0 ⊢
      generalize pp K Q n = Pn at i0 i1 ⊢
      generalize gb K Q n (k + 1) = G1 at i1 ⊢
      generalize gb K Q n k = G0 at i0 ⊢
      generalize pp K Q k = Pk at i0 i1 ⊢
      generalize pp K Q d = Pd at i0 i1 ⊢
      generalize Frobenius.pw K Q k = A at i0 i1 ⊢
      generalize Frobenius.pw K Q d = B at i0 i1 ⊢
      calc _ = K.add (K.mul (K.mul (K.mul G1 (K.mul Pk (K.add K.one (K.neg (K.mul A Q))))) Pd) (K.add K.one (K.neg (K.mul B Q))))
            (K.mul (K.mul (K.mul B Q) (K.add K.one (K.neg (K.mul A Q)))) (K.mul (K.mul G0 Pk) (K.mul Pd (K.add K.one (K.neg (K.mul B Q)))))) := by lib_ring
        _ = _ := by rw [i1, i0]; lib_ring
    | inr hg =>
      have e : k = n := Nat.le_antisymm hkn hg
      subst e
      rw [gb_big K Q k (k + 1) (Nat.lt_succ_self k), gb_self, show k - k = 0 from sub_add_r k 0]
      show K.mul (K.mul (K.add K.zero (K.mul K.one K.one)) (K.mul (pp K Q k) (K.add K.one (K.neg (Frobenius.pw K Q (k + 1)))))) K.one = _
      lib_ring
where
  sub_add_l' (s m : Nat) : s + m - m = s := by
    have h := LibInt.nsub_add_add s 0 m
    rw [Nat.zero_add] at h; exact h

end QBinom

#print axioms QBinom.gb_self
#print axioms QBinom.gb_pp
