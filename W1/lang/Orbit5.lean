/-
  lang/Orbit5 — T43, cycle 356: counting orbits of an order-5 map by sums (the orbit tool needed for G4).

    min_or       min a b = a ∨ min a b = b
    eqI          [a = b] as an integer (Nat equality, by cases)
    one_min5     for pairwise distinct a, b, c, d, e: exactly one of them equals min a (min b (min c (min d e)))
    orbit5       τ⁵ = id, H∘τ = H, H = 0 at fixed points ⟹ Σ_x H(x) = 5·Σ_x H(x)·[x is the least of its orbit]
  Lean 4 core only, proofs by hand (lib_int, lib_nat), no axioms.
-/
import W1.lang.Orbit3

namespace Orbit5

open FTAChain ZMod YMChain FiniteRecChain QChar ConicSum
open FiniteRecChain (ite_pos' ite_neg')

variable (m : Nat)

def mn (a b : Nat) : Nat := if a ≤ b then a else b

theorem mn_or (a b : Nat) : mn a b = a ∨ mn a b = b := by
  unfold mn
  by_cases h : a ≤ b
  · rw [ite_pos' _ _ h]; exact Or.inl rfl
  · rw [ite_neg' _ _ h]; exact Or.inr rfl

theorem mn_le_l (a b : Nat) : mn a b ≤ a := by
  unfold mn
  by_cases h : a ≤ b
  · rw [ite_pos' _ _ h]; exact Nat.le_refl a
  · rw [ite_neg' _ _ h]; exact Nat.le_of_lt (Nat.lt_of_not_le h)

theorem mn_le_r (a b : Nat) : mn a b ≤ b := by
  unfold mn
  by_cases h : a ≤ b
  · rw [ite_pos' _ _ h]; exact h
  · rw [ite_neg' _ _ h]; exact Nat.le_refl b

def eqI (a b : Nat) : Int := if a = b then 1 else 0

def m5 (a b c d e : Nat) : Nat := mn a (mn b (mn c (mn d e)))

/-- **Exactly one of five distinct numbers is the minimum.** -/
theorem one_min5 (a b c d e : Nat) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    eqI a (m5 a b c d e) + eqI b (m5 a b c d e) + eqI c (m5 a b c d e) + eqI d (m5 a b c d e) + eqI e (m5 a b c d e) = 1 := by
  unfold eqI
  have hmem : m5 a b c d e = a ∨ m5 a b c d e = b ∨ m5 a b c d e = c ∨ m5 a b c d e = d ∨ m5 a b c d e = e := by
    unfold m5
    rcases mn_or a (mn b (mn c (mn d e))) with h | h
    · exact Or.inl h
    rw [h]
    rcases mn_or b (mn c (mn d e)) with h | h
    · exact Or.inr (Or.inl h)
    rw [h]
    rcases mn_or c (mn d e) with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    rw [h]
    rcases mn_or d e with h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  rcases hmem with h | h | h | h | h <;> rw [h]
  · rw [ite_pos' _ _ rfl, ite_neg' _ _ (fun e' => hab e'.symm), ite_neg' _ _ (fun e' => hac e'.symm), ite_neg' _ _ (fun e' => had e'.symm), ite_neg' _ _ (fun e' => hae e'.symm)]; rfl
  · rw [ite_neg' _ _ hab, ite_pos' _ _ rfl, ite_neg' _ _ (fun e' => hbc e'.symm), ite_neg' _ _ (fun e' => hbd e'.symm), ite_neg' _ _ (fun e' => hbe e'.symm)]; rfl
  · rw [ite_neg' _ _ hac, ite_neg' _ _ hbc, ite_pos' _ _ rfl, ite_neg' _ _ (fun e' => hcd e'.symm), ite_neg' _ _ (fun e' => hce e'.symm)]; rfl
  · rw [ite_neg' _ _ had, ite_neg' _ _ hbd, ite_neg' _ _ hcd, ite_pos' _ _ rfl, ite_neg' _ _ (fun e' => hde e'.symm)]; rfl
  · rw [ite_neg' _ _ hae, ite_neg' _ _ hbe, ite_neg' _ _ hce, ite_neg' _ _ hde, ite_pos' _ _ rfl]; rfl

theorem m5_le (a b c d e : Nat) : m5 a b c d e ≤ a ∧ m5 a b c d e ≤ b ∧ m5 a b c d e ≤ c ∧ m5 a b c d e ≤ d ∧ m5 a b c d e ≤ e := by
  unfold m5
  refine ⟨mn_le_l _ _, Nat.le_trans (mn_le_r _ _) (mn_le_l _ _), Nat.le_trans (mn_le_r _ _) (Nat.le_trans (mn_le_r _ _) (mn_le_l _ _)),
    Nat.le_trans (mn_le_r _ _) (Nat.le_trans (mn_le_r _ _) (Nat.le_trans (mn_le_r _ _) (mn_le_l _ _))),
    Nat.le_trans (mn_le_r _ _) (Nat.le_trans (mn_le_r _ _) (Nat.le_trans (mn_le_r _ _) (mn_le_r _ _)))⟩

theorem m5_mem (a b c d e : Nat) : m5 a b c d e = a ∨ m5 a b c d e = b ∨ m5 a b c d e = c ∨ m5 a b c d e = d ∨ m5 a b c d e = e := by
  unfold m5
  rcases mn_or a (mn b (mn c (mn d e))) with h | h
  · exact Or.inl h
  rw [h]
  rcases mn_or b (mn c (mn d e)) with h | h
  · exact Or.inr (Or.inl h)
  rw [h]
  rcases mn_or c (mn d e) with h | h
  · exact Or.inr (Or.inr (Or.inl h))
  rw [h]
  rcases mn_or d e with h | h
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

/-- the minimum of five numbers does not depend on the cyclic order. -/
theorem m5_rot (a b c d e : Nat) : m5 b c d e a = m5 a b c d e := by
  have l1 := m5_le a b c d e
  have l2 := m5_le b c d e a
  apply Nat.le_antisymm
  · rcases m5_mem a b c d e with h | h | h | h | h <;> rw [h]
    · exact l2.2.2.2.2
    · exact l2.1
    · exact l2.2.1
    · exact l2.2.2.1
    · exact l2.2.2.2.1
  · rcases m5_mem b c d e a with h | h | h | h | h <;> rw [h]
    · exact l1.2.1
    · exact l1.2.2.1
    · exact l1.2.2.2.1
    · exact l1.2.2.2.2
    · exact l1.1

section General
variable {G : Type} [DecidableEq G]

/-- **Orbits of an order-5 map**, on any completely listed type with an injective code: Σ H = 5·Σ H·[x least in its orbit]. -/
theorem orbit5 (els : List G) (hc : Complete LibInt.intR els) (code : G → Nat) (hinj : ∀ u v, code u = code v → u = v)
    (sg : G → G) (h5 : ∀ x, sg (sg (sg (sg (sg (x))))) = x) (H : G → Int) (hH : ∀ x, H (sg x) = H x) (hfix : ∀ x, sg x = x → H x = 0) :
    sumK LibInt.intR H els = 5 * sumK LibInt.intR (fun x => H x * eqI (code x) (m5 (code x) (code (sg (x))) (code (sg (sg (x)))) (code (sg (sg (sg (x))))) (code (sg (sg (sg (sg (x)))))))) els := by
  let Ls : G → Int := fun x => eqI (code x) (m5 (code x) (code (sg (x))) (code (sg (sg (x)))) (code (sg (sg (sg (x))))) (code (sg (sg (sg (sg (x)))))))
  have f2 : ∀ x, sg (sg (x)) = x → sg x = x := fun x e => by
    calc sg (x) = sg (sg (sg (sg (sg (sg (x)))))) := by rw [h5]
      _ = x := by rw [e, e, e]
  have f3 : ∀ x, sg (sg (sg (x))) = x → sg x = x := fun x e => by
    calc sg (x) = sg (sg (sg (sg (sg (sg (x)))))) := by rw [h5]
      _ = x := by rw [e, e]
  have f4 : ∀ x, sg (sg (sg (sg (x)))) = x → sg x = x := fun x e => by
    calc sg (x) = sg (sg (sg (sg (sg (sg (sg (sg (sg (sg (sg (sg (sg (sg (sg (sg (x)))))))))))))))) := by rw [h5, h5, h5]
      _ = x := by rw [e, e, e, e]
  have hpt : ∀ x, H x = H x * Ls x + H x * Ls (sg (x)) + H x * Ls (sg (sg (x))) + H x * Ls (sg (sg (sg (x)))) + H x * Ls (sg (sg (sg (sg (x))))) := fun x => by
    by_cases hx : sg x = x
    · rw [hfix x hx]; lib_int
    · have ne : ∀ u v : G, u ≠ v → code u ≠ code v := fun u v h e => h (hinj u v e)
      -- the five orbit elements are pairwise distinct
      have d01 : sg (x) ≠ x := hx
      have d02 : sg (sg (x)) ≠ x := fun e => hx (f2 x e)
      have d03 : sg (sg (sg (x))) ≠ x := fun e => hx (f3 x e)
      have d04 : sg (sg (sg (sg (x)))) ≠ x := fun e => hx (f4 x e)
      have shift : ∀ y z : G, y ≠ z → sg y ≠ sg z := fun y z h e => h (by
        calc y = sg (sg (sg (sg (sg (y))))) := (h5 y).symm
          _ = sg (sg (sg (sg (sg (z))))) := by rw [show sg (y) = sg (z) from e]
          _ = z := h5 z)
      have d12 := shift _ _ d01; have d13 := shift _ _ d02; have d14 := shift _ _ d03
      have d23 := shift _ _ d12; have d24 := shift _ _ d13; have d34 := shift _ _ d23
      have hm := one_min5 (code x) (code (sg (x))) (code (sg (sg (x)))) (code (sg (sg (sg (x))))) (code (sg (sg (sg (sg (x))))))
        (ne _ _ (fun e => d01 e.symm)) (ne _ _ (fun e => d02 e.symm)) (ne _ _ (fun e => d03 e.symm)) (ne _ _ (fun e => d04 e.symm))
        (ne _ _ (fun e => d12 e.symm)) (ne _ _ (fun e => d13 e.symm)) (ne _ _ (fun e => d14 e.symm))
        (ne _ _ (fun e => d23 e.symm)) (ne _ _ (fun e => d24 e.symm)) (ne _ _ (fun e => d34 e.symm))
      have r1 : Ls (sg (x)) = eqI (code (sg (x))) (m5 (code x) (code (sg (x))) (code (sg (sg (x)))) (code (sg (sg (sg (x))))) (code (sg (sg (sg (sg (x))))))) := by
        show eqI _ (m5 _ _ _ _ (code (sg (sg (sg (sg (sg (x)))))))) = _; rw [h5, m5_rot]
      have r2 : Ls (sg (sg (x))) = eqI (code (sg (sg (x)))) (m5 (code x) (code (sg (x))) (code (sg (sg (x)))) (code (sg (sg (sg (x))))) (code (sg (sg (sg (sg (x))))))) := by
        show eqI _ (m5 _ _ _ (code (sg (sg (sg (sg (sg (x))))))) (code (sg (sg (sg (sg (sg (sg (x))))))))) = _; rw [h5, m5_rot, m5_rot]
      have r3 : Ls (sg (sg (sg (x)))) = eqI (code (sg (sg (sg (x))))) (m5 (code x) (code (sg (x))) (code (sg (sg (x)))) (code (sg (sg (sg (x))))) (code (sg (sg (sg (sg (x))))))) := by
        show eqI _ (m5 _ _ (code (sg (sg (sg (sg (sg (x))))))) (code (sg (sg (sg (sg (sg (sg (x)))))))) (code (sg (sg (sg (sg (sg (sg (sg (x)))))))))) = _; rw [h5, m5_rot, m5_rot, m5_rot]
      have r4 : Ls (sg (sg (sg (sg (x))))) = eqI (code (sg (sg (sg (sg (x)))))) (m5 (code x) (code (sg (x))) (code (sg (sg (x)))) (code (sg (sg (sg (x))))) (code (sg (sg (sg (sg (x))))))) := by
        show eqI _ (m5 _ (code (sg (sg (sg (sg (sg (x))))))) (code (sg (sg (sg (sg (sg (sg (x)))))))) (code (sg (sg (sg (sg (sg (sg (sg (x))))))))) (code (sg (sg (sg (sg (sg (sg (sg (sg (x))))))))))) = _; rw [h5, m5_rot, m5_rot, m5_rot, m5_rot]
      rw [r1, r2, r3, r4]
      show H x = H x * eqI (code x) _ + _ + _ + _ + _
      generalize m5 (code x) (code (sg (x))) (code (sg (sg (x)))) (code (sg (sg (sg (x))))) (code (sg (sg (sg (sg (x)))))) = μ at hm ⊢
      generalize eqI (code x) μ = u0 at hm ⊢; generalize eqI (code (sg (x))) μ = u1 at hm ⊢
      generalize eqI (code (sg (sg (x)))) μ = u2 at hm ⊢; generalize eqI (code (sg (sg (sg (x))))) μ = u3 at hm ⊢
      generalize eqI (code (sg (sg (sg (sg (x)))))) μ = u4 at hm ⊢
      calc H x = H x * (u0 + u1 + u2 + u3 + u4) := by rw [hm]; lib_int
        _ = _ := by lib_int
  have q1 : sumK LibInt.intR (fun x => H x * Ls (sg (x))) els = sumK LibInt.intR (fun x => H x * Ls x) els := by
    refine Eq.trans ?_ (FiniteRecChain.reindex LibInt.intR els hc (fun x => sg (x)) (fun x => sg (sg (sg (sg (x))))) (fun x => h5 x) (fun y => by show sg (sg (sg (sg (sg y)))) = y; exact h5 y) (fun y => H y * Ls y))
    exact sumK_ext LibInt.intR _ _ (fun x => by show H x * Ls (sg (x)) = H (sg (x)) * Ls (sg (x)); rw [hH]) _
  have q2 : sumK LibInt.intR (fun x => H x * Ls (sg (sg (x)))) els = sumK LibInt.intR (fun x => H x * Ls x) els := by
    refine Eq.trans ?_ (FiniteRecChain.reindex LibInt.intR els hc (fun x => sg (sg (x))) (fun x => sg (sg (sg (x)))) (fun x => h5 x) (fun y => by show sg (sg (sg (sg (sg y)))) = y; exact h5 y) (fun y => H y * Ls y))
    exact sumK_ext LibInt.intR _ _ (fun x => by show H x * Ls (sg (sg (x))) = H (sg (sg (x))) * Ls (sg (sg (x))); rw [hH, hH]) _
  have q3 : sumK LibInt.intR (fun x => H x * Ls (sg (sg (sg (x))))) els = sumK LibInt.intR (fun x => H x * Ls x) els := by
    refine Eq.trans ?_ (FiniteRecChain.reindex LibInt.intR els hc (fun x => sg (sg (sg (x)))) (fun x => sg (sg (x))) (fun x => h5 x) (fun y => by show sg (sg (sg (sg (sg y)))) = y; exact h5 y) (fun y => H y * Ls y))
    exact sumK_ext LibInt.intR _ _ (fun x => by show H x * Ls (sg (sg (sg (x)))) = H (sg (sg (sg (x)))) * Ls (sg (sg (sg (x)))); rw [hH, hH, hH]) _
  have q4 : sumK LibInt.intR (fun x => H x * Ls (sg (sg (sg (sg (x)))))) els = sumK LibInt.intR (fun x => H x * Ls x) els := by
    refine Eq.trans ?_ (FiniteRecChain.reindex LibInt.intR els hc (fun x => sg (sg (sg (sg (x))))) (fun x => sg (x)) (fun x => h5 x) (fun y => by show sg (sg (sg (sg (sg y)))) = y; exact h5 y) (fun y => H y * Ls y))
    exact sumK_ext LibInt.intR _ _ (fun x => by show H x * Ls (sg (sg (sg (sg (x))))) = H (sg (sg (sg (sg (x))))) * Ls (sg (sg (sg (sg (x))))); rw [hH, hH, hH, hH]) _
  rw [sumK_ext LibInt.intR _ _ hpt, QuadDiagonal.sI_add, QuadDiagonal.sI_add, QuadDiagonal.sI_add, QuadDiagonal.sI_add, q1, q2, q3, q4]
  generalize sumK LibInt.intR (fun x => H x * Ls x) els = T
  lib_int

end General

end Orbit5

#print axioms Orbit5.mn_or
#print axioms Orbit5.mn_le_l
#print axioms Orbit5.mn_le_r
#print axioms Orbit5.one_min5
#print axioms Orbit5.m5_le
#print axioms Orbit5.m5_mem
#print axioms Orbit5.m5_rot
#print axioms Orbit5.orbit5
