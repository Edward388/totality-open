/-
  lang/DilT — T51 / G4 (b2), step (E1a-0b): **q ↦ q² as a ring map R[q]/(q^M) → R[q]/(q^(2M))**.
    dl          dl a = tab (2M) (dil (nth a))   (the coefficients of a(q²))
    par         every k is 2j or 2j + 1
    half_lt     2j < 2M ⇒ j < M, and 2j + 1 < 2M ⇒ j < M
    nth_dl      nth (dl a) k = dil (nth a) k for k < 2M
    dl_mul      dl (a·b) = dl a · dl b
    dl_add      dl (a + b) = dl a + dl b
  Lean 4 core only, proofs by hand, no axioms.
-/
import W1.lang.DilQ
import W1.lang.TruncC
import W1.lang.PSer

namespace DilT

open GLnLocal Trunc DilQ

variable {R : Type} (K : DetChain.CRing R) (M : Nat)

def dl (a : Tup R M) : Tup R (2 * M) := tab (2 * M) (dil K (nth K M a))

theorem par : ∀ k : Nat, ∃ j, k = 2 * j ∨ k = 2 * j + 1
  | 0 => ⟨0, Or.inl rfl⟩
  | k + 1 => match par k with
    | ⟨j, Or.inl h⟩ => ⟨j, Or.inr (congrArg (· + 1) h)⟩
    | ⟨j, Or.inr h⟩ => ⟨j + 1, Or.inl ((congrArg (· + 1) h).trans rfl)⟩

theorem half_lt : ∀ j N : Nat, 2 * j < 2 * N → j < N
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | 0, _ + 1, _ => Nat.zero_lt_succ _
  | j + 1, N + 1, h => Nat.succ_lt_succ (half_lt j N
      (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (show 2 * j + 1 + 1 < 2 * N + 1 + 1 from h))))

theorem half_lt1 (j N : Nat) (h : 2 * j + 1 < 2 * N) : j < N := half_lt j N (Nat.lt_of_succ_lt h)

theorem nth_dl (a : Tup R M) (k : Nat) (hk : k < 2 * M) : nth K (2 * M) (dl K M a) k = dil K (nth K M a) k :=
  nth_tab K (2 * M) _ k hk

theorem conv_tab (f g : Nat → R) (k : Nat) (hk : k < 2 * M) :
    conv K (nth K (2 * M) (tab (2 * M) f)) (nth K (2 * M) (tab (2 * M) g)) k = conv K f g k := by
  rw [conv_dep_left K _ f _ k (fun j hj => nth_tab K (2 * M) f j (Nat.lt_of_le_of_lt hj hk))]
  exact conv_dep K f _ g k (fun j hj => nth_tab K (2 * M) g j (Nat.lt_of_le_of_lt hj hk))

/-- **q ↦ q² is multiplicative.** -/
theorem dl_mul (a b : Tup R M) : dl K M ((TR K M).mul a b) = (TR K (2 * M)).mul (dl K M a) (dl K M b) := by
  apply tup_ext K (2 * M)
  intro k hk
  rw [nth_dl K M _ k hk, Trunc.nth_mul K (2 * M) _ _ k hk]
  unfold dl
  rw [conv_tab K M _ _ k hk]
  obtain ⟨j, hj | hj⟩ := par k
  · subst hj
    rw [dil_even K j, conv_dil K j, Trunc.nth_mul K M a b j (half_lt j M hk)]
  · subst hj
    rw [dil_odd K j, conv_dil1 K j]

/-- **q ↦ q² is additive.** -/
theorem dl_add (a b : Tup R M) : dl K M ((TR K M).add a b) = (TR K (2 * M)).add (dl K M a) (dl K M b) := by
  apply tup_ext K (2 * M)
  intro k hk
  rw [nth_dl K M _ k hk, Trunc.nth_add K (2 * M) _ _ k hk, nth_dl K M a k hk, nth_dl K M b k hk]
  obtain ⟨j, hj | hj⟩ := par k
  · subst hj
    rw [dil_even K j, dil_even K j, dil_even K j, Trunc.nth_add K M a b j (half_lt j M hk)]
  · subst hj
    rw [dil_odd K j, dil_odd K j, dil_odd K j, K.zero_add]

end DilT

#print axioms DilT.dl
#print axioms DilT.par
#print axioms DilT.half_lt
#print axioms DilT.half_lt1
#print axioms DilT.nth_dl
#print axioms DilT.conv_tab
#print axioms DilT.dl_mul
#print axioms DilT.dl_add
