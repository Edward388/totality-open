/-
  lang/FinList — T43, cycle 78: from a complete element list to a distinct list of the nonzero elements.

  For an FF of order q = 2h + 1:
    cnt, cnt_int         the natural-number count of z in a list, and Σ δ(y, z) = cnt
    dist_of_complete     a complete list has no repetitions (RootBound.Dist)
    len_els              its length is q
    nzL, dist_nzL, len_nzL, mem_nzL   the nonzero elements, distinct, q − 1 of them
  Input for the root bound in a general finite field (non-roots of x^d − 1, cyclicity of 𝔽_q^×).

  Lean 4 core only, proofs by hand (lib_nat, lib_int), no axioms.
-/
import W1.lang.FinField
import W1.lang.RootBound
import W1.lib.Semi

namespace FinList

open YMChain FiniteRecChain FinField

variable {R : Type} [DecidableEq R]

def cnt (z : R) : List R → Nat
  | [] => 0
  | a :: l => (if a = z then 1 else 0) + cnt z l

theorem cnt_int (z : R) : ∀ l : List R, sumK LibInt.intR (fun y => delta LibInt.intR y z) l = Int.ofNat (cnt z l)
  | [] => rfl
  | a :: l => by
    show delta LibInt.intR a z + sumK LibInt.intR _ l = Int.ofNat ((if a = z then 1 else 0) + cnt z l)
    rw [cnt_int z l]
    unfold delta
    by_cases h : a = z
    · rw [ite_pos' _ _ h, ite_pos' _ _ h]; rfl
    · rw [ite_neg' _ _ h, ite_neg' _ _ h]; show (0 : Int) + Int.ofNat (cnt z l) = Int.ofNat (0 + cnt z l); rw [Nat.zero_add]; lib_int

theorem cnt_pos (z : R) : ∀ l : List R, memL z l → 1 ≤ cnt z l
  | [], h => False.elim h
  | a :: l, h => by
    show 1 ≤ (if a = z then 1 else 0) + cnt z l
    cases h with
    | inl e => rw [ite_pos' _ _ e.symm]; exact Nat.le_add_right 1 _
    | inr e => exact Nat.le_trans (cnt_pos z l e) (Nat.le_add_left _ _)

theorem dist_of_le_one : ∀ l : List R, (∀ z, cnt z l ≤ 1) → RootBound.Dist l
  | [], _ => trivial
  | a :: l, h => by
    refine ⟨fun s hs e => ?_, dist_of_le_one l (fun z => Nat.le_trans (Nat.le_add_left _ _) (h z))⟩
    have h1 := h a
    have h2 := cnt_pos a l (e ▸ hs)
    have : 2 ≤ cnt a (a :: l) := by
      show 2 ≤ (if a = a then 1 else 0) + cnt a l
      rw [ite_pos' _ _ rfl, Nat.add_comm]; exact Nat.succ_le_succ h2
    exact Nat.not_succ_le_self 1 (Nat.le_trans this h1)

theorem dist_of_complete (l : List R) (hc : Complete LibInt.intR l) : RootBound.Dist l :=
  dist_of_le_one l (fun z => by
    have := (cnt_int z l).symm.trans (hc z)
    have e : cnt z l = 1 := Int.ofNat.inj this
    rw [e]; exact Nat.le_refl 1)

omit [DecidableEq R] in
theorem len_int : ∀ l : List R, sumK LibInt.intR (fun _ => (1 : Int)) l = Int.ofNat l.length
  | [] => rfl
  | _ :: l => by
    show 1 + sumK LibInt.intR (fun _ => (1 : Int)) l = Int.ofNat (l.length + 1)
    rw [len_int l]; show 1 + Int.ofNat l.length = Int.ofNat l.length + 1; lib_int

variable (F : FF R)

theorem len_els : F.els.length = 2 * F.h + 1 := Int.ofNat.inj ((len_int F.els).symm.trans F.card)

def nzL (z : R) : List R → List R
  | [] => []
  | a :: l => if a = z then nzL z l else a :: nzL z l

theorem mem_nzL (z s : R) : ∀ l : List R, memL s (nzL z l) → memL s l ∧ s ≠ z
  | [], h => False.elim h
  | a :: l, h => by
    unfold nzL at h
    by_cases e : a = z
    · rw [ite_pos' _ _ e] at h
      have := mem_nzL z s l h
      exact ⟨Or.inr this.1, this.2⟩
    · rw [ite_neg' _ _ e] at h
      cases h with
      | inl e' => exact ⟨Or.inl e', fun hz => e (e' ▸ hz)⟩
      | inr e' =>
        have := mem_nzL z s l e'
        exact ⟨Or.inr this.1, this.2⟩

theorem dist_nzL (z : R) : ∀ l : List R, RootBound.Dist l → RootBound.Dist (nzL z l)
  | [], _ => trivial
  | a :: l, hd => by
    unfold nzL
    by_cases e : a = z
    · rw [ite_pos' _ _ e]; exact dist_nzL z l hd.2
    · rw [ite_neg' _ _ e]
      exact ⟨fun s hs => hd.1 s (mem_nzL z s l hs).1, dist_nzL z l hd.2⟩

theorem len_nzL (z : R) : ∀ l : List R, (nzL z l).length + cnt z l = l.length
  | [] => rfl
  | a :: l => by
    unfold nzL cnt
    by_cases e : a = z
    · rw [ite_pos' _ _ e, ite_pos' _ _ e]
      show (nzL z l).length + (1 + cnt z l) = l.length + 1
      rw [← len_nzL z l]; lib_nat
    · rw [ite_neg' _ _ e, ite_neg' _ _ e]
      show (nzL z l).length + 1 + (0 + cnt z l) = l.length + 1
      rw [← len_nzL z l]; lib_nat

/-- **The nonzero elements**: a distinct list of length q − 1 = 2h. -/
theorem nz_list : RootBound.Dist (nzL F.K.zero F.els) ∧ (nzL F.K.zero F.els).length = 2 * F.h ∧
    (∀ s, memL s (nzL F.K.zero F.els) → s ≠ F.K.zero) := by
  have hc1 : cnt F.K.zero F.els = 1 := Int.ofNat.inj ((cnt_int F.K.zero F.els).symm.trans (F.comp F.K.zero))
  have hl := len_nzL F.K.zero F.els
  rw [hc1, len_els F] at hl
  exact ⟨dist_nzL _ _ (dist_of_complete _ F.comp), Nat.succ.inj hl, fun s hs => (mem_nzL _ s _ hs).2⟩

theorem mem_els (z : R) : memL z F.els := by
  have hc1 : cnt z F.els = 1 := Int.ofNat.inj ((cnt_int z F.els).symm.trans (F.comp z))
  have : ∀ l : List R, 1 ≤ cnt z l → memL z l := by
    intro l
    induction l with
    | nil => intro h; exact absurd h (Nat.not_succ_le_zero 0)
    | cons a l ih =>
      intro h
      by_cases e : a = z
      · exact Or.inl e.symm
      · right; apply ih
        have : cnt z (a :: l) = cnt z l := by show (if a = z then 1 else 0) + cnt z l = _; rw [ite_neg' _ _ e, Nat.zero_add]
        rw [← this]; exact h
  exact this _ (by rw [hc1]; exact Nat.le_refl 1)

end FinList

#print axioms FinList.cnt_int
#print axioms FinList.cnt_pos
#print axioms FinList.dist_of_le_one
#print axioms FinList.dist_of_complete
#print axioms FinList.len_int
#print axioms FinList.len_els
#print axioms FinList.mem_nzL
#print axioms FinList.dist_nzL
#print axioms FinList.len_nzL
#print axioms FinList.nz_list
#print axioms FinList.mem_els
