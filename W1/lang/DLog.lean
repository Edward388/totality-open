/-
  lang/DLog — T43, cycle 52: discrete logarithms in 𝔽_p — every unit is a power of a primitive root, and sums over 𝔽_p
  split as F(0) + Σ_k F(g^k).

  p = J + 2, g of order p − 1 (PrimRoot.primitive_root), pows n = [g^(n−1), …, g^0].
    pw_ne_zero      g ≠ 0 ⇒ g^k ≠ 0
    pows_dist       g^0, …, g^(p−2) are pairwise distinct
    every_unit      a ≠ 0 ⇒ a = g^k for some k < p − 1          (pigeonhole: p + 1 distinct values below p otherwise)
    count_dist      Σ_{s ∈ l} δ(a, s) = 1 for a ∈ l, l distinct
    sum_split       Σ_a F(a) = F(0) + Σ_{s ∈ pows (p−1)} F(s)
  Used next: grouping the cubic Jacobsthal sums over the classes g^(3q + i) (i = 0, 1, 2).

  Lean 4 core only, proofs by hand, no axioms.
-/
import W1.lang.PrimRoot
import W1.lang.TwoSquares
import W1.lang.HasseCM
import W1.lang.Eisen

namespace DLog

open FTAChain ZMod YMChain FiniteRecChain OrdMul Pigeon

variable (J : Nat)

def pows (g : Zp (J + 1)) : Nat → List (Zp (J + 1))
  | 0 => []
  | n + 1 => Frobenius.pw (ring (J + 1)) g n :: pows g n

theorem pw_ne_zero (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (g : Zp (J + 1)) (hg : g ≠ (ring (J + 1)).zero) :
    ∀ k, Frobenius.pw (ring (J + 1)) g k ≠ (ring (J + 1)).zero
  | 0 => PowerSum.one_ne_zero' J
  | k + 1 => fun e => by
    cases nozd J hpr _ _ e with
    | inl h => exact pw_ne_zero hpr g hg k h
    | inr h => exact hg h

theorem mem_pows (g : Zp (J + 1)) (s : Zp (J + 1)) : ∀ n, memL s (pows J g n) → ∃ k, k < n ∧ s = Frobenius.pw (ring (J + 1)) g k
  | 0, h => False.elim h
  | n + 1, h => by
    cases h with
    | inl e => exact ⟨n, Nat.lt_succ_self n, e⟩
    | inr e =>
      match mem_pows g s n e with
      | ⟨k, hk, hs⟩ => exact ⟨k, Nat.lt_succ_of_lt hk, hs⟩

theorem pw_inj (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (g : Zp (J + 1)) (hg : Ord (ring (J + 1)) g (J + 1))
    (k l : Nat) (hkl : k < l) (hl : l < J + 1) : Frobenius.pw (ring (J + 1)) g k ≠ Frobenius.pw (ring (J + 1)) g l := fun e => by
  have hg0 : g ≠ (ring (J + 1)).zero := fun h => by
    have := hg.1; rw [h, HasseCM.pw_zero_succ] at this; exact PowerSum.one_ne_zero' J this.symm
  match Nat.le.dest hkl with
  | ⟨d, hd⟩ =>
    have hl' : l = k + (d + 1) := by rw [← hd]; exact (Nat.succ_add k d)
    rw [hl', HasseCM.pw_add'] at e
    have h0 : (ring (J + 1)).mul (Frobenius.pw (ring (J + 1)) g k) ((ring (J + 1)).add (Frobenius.pw (ring (J + 1)) g (d + 1)) ((ring (J + 1)).neg (ring (J + 1)).one)) = (ring (J + 1)).zero := by
      rw [(ring (J + 1)).distrib, ← e, mul_neg_r (ring (J + 1)), (ring (J + 1)).mul_comm _ (ring (J + 1)).one, (ring (J + 1)).one_mul, (ring (J + 1)).add_neg]
    cases nozd J hpr _ _ h0 with
    | inl h => exact pw_ne_zero J hpr g hg0 k h
    | inr h =>
      have h1 := hg.2 (d + 1) (Eisen.eq_of_sub_zero J _ _ h)
      match h1 with
      | ⟨c, hc⟩ =>
        cases c with
        | zero => rw [Nat.mul_zero] at hc; exact Nat.noConfusion hc
        | succ c =>
          have : J + 1 ≤ d + 1 := by rw [hc, Nat.mul_succ]; exact Nat.le_add_left _ _
          have hdl : d + 1 ≤ l := by rw [hl']; exact Nat.le_add_left _ _
          exact Nat.lt_irrefl l (Nat.lt_of_lt_of_le hl (Nat.le_trans this hdl))

theorem pows_dist (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (g : Zp (J + 1)) (hg : Ord (ring (J + 1)) g (J + 1)) :
    ∀ n, n ≤ J + 1 → Dist (pows J g n)
  | 0, _ => trivial
  | n + 1, hn => ⟨fun s hs => by
      match mem_pows J g s n hs with
      | ⟨k, hk, e⟩ => rw [e]; exact pw_inj J hpr g hg k n hk (Nat.lt_of_succ_le hn),
    pows_dist hpr g hg n (Nat.le_of_succ_le hn)⟩

theorem len_pows (g : Zp (J + 1)) : ∀ n, (pows J g n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (len_pows g n)

theorem find_mem (a : Zp (J + 1)) : ∀ l : List (Zp (J + 1)), memL a l ∨ ¬ memL a l
  | [] => Or.inr (fun h => h)
  | b :: l => by
    by_cases h : a = b
    · exact Or.inl (Or.inl h)
    · cases find_mem a l with
      | inl h' => exact Or.inl (Or.inr h')
      | inr h' => exact Or.inr (fun hh => by cases hh with
        | inl e => exact h e
        | inr e => exact h' e)

/-- **Every unit is a power of g.** -/
theorem every_unit (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (g : Zp (J + 1)) (hg : Ord (ring (J + 1)) g (J + 1))
    (a : Zp (J + 1)) (ha : a ≠ (ring (J + 1)).zero) : memL a (pows J g (J + 1)) := by
  have hg0 : g ≠ (ring (J + 1)).zero := fun h => by
    have := hg.1; rw [h, HasseCM.pw_zero_succ] at this; exact PowerSum.one_ne_zero' J this.symm
  cases find_mem J a (pows J g (J + 1)) with
  | inl h => exact h
  | inr h =>
    exfalso
    have hz : ∀ s, memL s (pows J g (J + 1)) → s ≠ (ring (J + 1)).zero := fun s hs => by
      match mem_pows J g s _ hs with
      | ⟨k, _, e⟩ => rw [e]; exact pw_ne_zero J hpr g hg0 k
    have hd : Dist ((ring (J + 1)).zero :: a :: pows J g (J + 1)) :=
      ⟨fun s hs => by
          cases hs with
          | inl e => rw [e]; exact ha
          | inr e => exact hz s e,
       ⟨fun s hs e => h (e ▸ hs), pows_dist J hpr g hg (J + 1) (Nat.le_refl _)⟩⟩
    have hv := TwoSquares.dist_map (fun x : Zp (J + 1) => x.val) (fun x y e => Subtype.ext e) _ hd
    have := pigeonhole (J + 1 + 1) _ hv (fun x hx => match TwoSquares.mem_map _ x _ hx with
      | ⟨y, _, ey⟩ => ey ▸ y.property)
    rw [TwoSquares.len_map] at this
    show False
    have hl : ((ring (J + 1)).zero :: a :: pows J g (J + 1)).length = J + 1 + 1 + 1 := by
      show Nat.succ (Nat.succ (pows J g (J + 1)).length) = _
      rw [len_pows]
    rw [hl] at this
    exact Nat.not_succ_le_self _ this

section Sums
variable {S : Type} (Rg : DetChain.CRing S)

theorem count_out (a : Zp (J + 1)) : ∀ l : List (Zp (J + 1)), ¬ memL a l → sumK Rg (fun s => delta Rg a s) l = Rg.zero
  | [], _ => rfl
  | b :: l, h => by
    show Rg.add (delta Rg a b) (sumK Rg (fun s => delta Rg a s) l) = Rg.zero
    rw [show delta Rg a b = Rg.zero from ite_neg' _ _ (fun e => h (Or.inl e)), count_out a l (fun h' => h (Or.inr h')),
      Rg.zero_add]

theorem count_in (a : Zp (J + 1)) : ∀ l : List (Zp (J + 1)), Dist l → memL a l → sumK Rg (fun s => delta Rg a s) l = Rg.one
  | [], _, h => False.elim h
  | b :: l, hd, h => by
    show Rg.add (delta Rg a b) (sumK Rg (fun s => delta Rg a s) l) = Rg.one
    by_cases e : a = b
    · rw [show delta Rg a b = Rg.one from ite_pos' _ _ e, count_out J Rg a l (fun h' => hd.1 a h' e), DetChain.add_zero']
    · cases h with
      | inl e' => exact absurd e' e
      | inr h' => rw [show delta Rg a b = Rg.zero from ite_neg' _ _ e, count_in a l hd.2 h', Rg.zero_add]

/-- **Σ_a F(a) = F(0) + Σ_k F(g^k).** -/
theorem sum_split (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (g : Zp (J + 1)) (hg : Ord (ring (J + 1)) g (J + 1))
    (F : Zp (J + 1) → S) :
    sumK Rg F (CMInert.allZ (J + 1) (J + 1 + 1))
      = Rg.add (F (ring (J + 1)).zero) (sumK Rg F (pows J g (J + 1))) := by
  have hc := CMInert.complete_allZ (J + 1) Rg
  have hg0 : g ≠ (ring (J + 1)).zero := fun h => by
    have := hg.1; rw [h, HasseCM.pw_zero_succ] at this; exact PowerSum.one_ne_zero' J this.symm
  have hd := pows_dist J hpr g hg (J + 1) (Nat.le_refl _)
  have pt : ∀ a, F a = Rg.add (Rg.mul (delta Rg a (ring (J + 1)).zero) (F a))
      (sumK Rg (fun s => Rg.mul (delta Rg a s) (F a)) (pows J g (J + 1))) := fun a => by
    rw [← sumK_mul, ← DetChain.right_distrib]
    by_cases ha : a = (ring (J + 1)).zero
    · rw [show delta Rg a (ring (J + 1)).zero = Rg.one from ite_pos' _ _ ha,
        count_out J Rg a _ (fun h => by
          match mem_pows J g a _ h with
          | ⟨k, _, e⟩ => exact pw_ne_zero J hpr g hg0 k (e.symm.trans ha)),
        DetChain.add_zero', Rg.one_mul]
    · rw [show delta Rg a (ring (J + 1)).zero = Rg.zero from ite_neg' _ _ ha, count_in J Rg a _ hd (every_unit J hpr g hg a ha),
        Rg.zero_add, Rg.one_mul]
  rw [sumK_ext Rg _ _ pt, sumK_add, pick Rg _ hc F (ring (J + 1)).zero, sumK_swap]
  congr 1
  exact sumK_ext Rg _ _ (fun s => pick Rg _ hc F s) _

end Sums

end DLog

#print axioms DLog.pw_ne_zero
#print axioms DLog.mem_pows
#print axioms DLog.pw_inj
#print axioms DLog.pows_dist
#print axioms DLog.len_pows
#print axioms DLog.find_mem
#print axioms DLog.every_unit
#print axioms DLog.count_out
#print axioms DLog.count_in
#print axioms DLog.sum_split
