/-
  lang/FinDLog — T43, cycle 80: discrete logarithms in any finite field of the interface.

  g a primitive root (FinCyclic), q − 1 = 2h.
    sumN, sumN_cnt     Σ_{z ∈ 𝔽_q} cnt z l = |l|            (each element of a list is counted once)
    len_le             a distinct list of nonzero elements has at most q − 1 entries
    pows, pows_dist    g⁰, …, g^(q−2) are distinct
    every_unit_ff      every unit is a power of g
    sum_split_ff       Σ_a F(a) = F(0) + Σ_k F(g^k)
  Port of lang/DLog to FinField.FF (used for the cubic chain over 𝔽_{p²}).

  Lean 4 core only, proofs by hand (lib_nat), no axioms.
-/
import W1.lang.FinCyclic
import W1.lang.FinMoment

namespace FinDLog

open FTAChain YMChain FiniteRecChain FinField OrdMul FinList

variable {R : Type} [DecidableEq R] (F : FF R)

def sumN {A : Type} (f : A → Nat) : List A → Nat
  | [] => 0
  | a :: l => f a + sumN f l

theorem sumN_add {A : Type} (f g : A → Nat) : ∀ l : List A, sumN (fun a => f a + g a) l = sumN f l + sumN g l
  | [] => rfl
  | a :: l => by show f a + g a + sumN _ l = (f a + sumN f l) + (g a + sumN g l); rw [sumN_add f g l]; lib_nat

theorem sumN_le {A : Type} (f g : A → Nat) (h : ∀ a, f a ≤ g a) : ∀ l : List A, sumN f l ≤ sumN g l
  | [] => Nat.le_refl 0
  | a :: l => Nat.add_le_add (h a) (sumN_le f g h l)

theorem cnt_eq_sumN (z : R) : ∀ l : List R, cnt z l = sumN (fun y => if y = z then 1 else 0) l
  | [] => rfl
  | a :: l => by show _ + cnt z l = _ + sumN _ l; rw [cnt_eq_sumN z l]

theorem cnt_els (a : R) : sumN (fun z => if a = z then 1 else 0) F.els = 1 := by
  have h1 : cnt a F.els = 1 := Int.ofNat.inj ((cnt_int a F.els).symm.trans (F.comp a))
  rw [cnt_eq_sumN] at h1
  have : ∀ l : List R, sumN (fun z => if a = z then 1 else 0) l = sumN (fun y => if y = a then 1 else 0) l := by
    intro l; induction l with
    | nil => rfl
    | cons b l ih =>
      show (if a = b then 1 else 0) + sumN (fun z => if a = z then 1 else 0) l
        = (if b = a then 1 else 0) + sumN (fun y => if y = a then 1 else 0) l
      rw [ih]
      by_cases e : a = b
      · rw [ite_pos' _ _ e, ite_pos' _ _ e.symm]
      · rw [ite_neg' _ _ e, ite_neg' _ _ (fun e' => e e'.symm)]
  exact (this _).trans h1

theorem sumN_cnt : ∀ l : List R, sumN (fun z => cnt z l) F.els = l.length
  | [] => by
    show sumN (fun _ => 0) F.els = 0
    have : ∀ l : List R, sumN (fun _ => (0 : Nat)) l = 0 := by
      intro l; induction l with
      | nil => rfl
      | cons _ l ih => show 0 + _ = 0; rw [ih]
    exact this _
  | a :: l => by
    show sumN (fun z => (if a = z then 1 else 0) + cnt z l) F.els = l.length + 1
    rw [sumN_add, cnt_els F a, sumN_cnt l]; lib_nat

theorem cnt_le_one_of_dist (z : R) : ∀ l : List R, RootBound.Dist l → cnt z l ≤ 1
  | [], _ => Nat.zero_le 1
  | a :: l, hd => by
    show (if a = z then 1 else 0) + cnt z l ≤ 1
    by_cases e : a = z
    · rw [ite_pos' _ _ e]
      have : cnt z l = 0 := by
        cases hc : cnt z l with
        | zero => rfl
        | succ c =>
          exfalso
          have hm : memL z l := by
            have : ∀ l' : List R, 1 ≤ cnt z l' → memL z l' := by
              intro l'; induction l' with
              | nil => intro h; exact absurd h (Nat.not_succ_le_zero 0)
              | cons b l' ih =>
                intro h
                by_cases eb : b = z
                · exact Or.inl eb.symm
                · right; apply ih
                  have : cnt z (b :: l') = cnt z l' := by show (if b = z then 1 else 0) + cnt z l' = _; rw [ite_neg' _ _ eb, Nat.zero_add]
                  rw [← this]; exact h
            exact this l (by rw [hc]; exact Nat.succ_le_succ (Nat.zero_le c))
          exact hd.1 z hm e.symm
      rw [this]; exact Nat.le_refl _
    · rw [ite_neg' _ _ e, Nat.zero_add]; exact cnt_le_one_of_dist z l hd.2

/-- **A distinct list of nonzero elements has at most q − 1 entries.** -/
theorem len_le (l : List R) (hd : RootBound.Dist l) (hz : ∀ s, memL s l → s ≠ F.K.zero) : l.length ≤ 2 * F.h := by
  rw [← sumN_cnt F l]
  have h0 : cnt F.K.zero l = 0 := by
    have : ∀ l' : List R, (∀ s, memL s l' → s ≠ F.K.zero) → cnt F.K.zero l' = 0 := by
      intro l'; induction l' with
      | nil => intro _; rfl
      | cons b l' ih =>
        intro h
        show (if b = F.K.zero then 1 else 0) + cnt F.K.zero l' = 0
        rw [ite_neg' _ _ (h b (Or.inl rfl)), ih (fun s hs => h s (Or.inr hs))]
    exact this l hz
  have hb : ∀ z, cnt z l ≤ (if z = F.K.zero then 0 else 1) := fun z => by
    by_cases e : z = F.K.zero
    · rw [ite_pos' _ _ e, e, h0]; exact Nat.le_refl 0
    · rw [ite_neg' _ _ e]; exact cnt_le_one_of_dist z l hd
  have hs := sumN_le _ _ hb F.els
  have hcount : sumN (fun z => if z = F.K.zero then 0 else 1) F.els + cnt F.K.zero F.els = F.els.length := by
    have : ∀ l' : List R, sumN (fun z => if z = F.K.zero then 0 else 1) l' + cnt F.K.zero l' = l'.length := by
      intro l'; induction l' with
      | nil => rfl
      | cons b l' ih =>
        show ((if b = F.K.zero then 0 else 1) + sumN (fun z => if z = F.K.zero then 0 else 1) l') + ((if b = F.K.zero then 1 else 0) + cnt F.K.zero l') = l'.length + 1
        by_cases e : b = F.K.zero
        · rw [ite_pos' _ _ e, ite_pos' _ _ e, ← ih]; lib_nat
        · rw [ite_neg' _ _ e, ite_neg' _ _ e, ← ih]; lib_nat
    exact this _
  have h1 : cnt F.K.zero F.els = 1 := Int.ofNat.inj ((cnt_int F.K.zero F.els).symm.trans (F.comp F.K.zero))
  rw [h1, len_els F] at hcount
  have : sumN (fun z => if z = F.K.zero then 0 else 1) F.els = 2 * F.h := Nat.succ.inj hcount
  rw [this] at hs
  exact hs

def pows (g : R) : Nat → List R
  | 0 => []
  | n + 1 => Frobenius.pw F.K g n :: pows g n

theorem pw_ne_zero (g : R) (hg : g ≠ F.K.zero) : ∀ k, Frobenius.pw F.K g k ≠ F.K.zero
  | 0 => FinConic.one_ne_zero F
  | k + 1 => fun e => by
    cases F.nozd _ _ e with
    | inl h => exact pw_ne_zero g hg k h
    | inr h => exact hg h

theorem mem_pows (g s : R) : ∀ n, memL s (pows F g n) → ∃ k, k < n ∧ s = Frobenius.pw F.K g k
  | 0, h => False.elim h
  | n + 1, h => by
    cases h with
    | inl e => exact ⟨n, Nat.lt_succ_self n, e⟩
    | inr e => match mem_pows g s n e with | ⟨k, hk, hs⟩ => exact ⟨k, Nat.lt_succ_of_lt hk, hs⟩

theorem g_ne_zero (g : R) (hg : Ord F.K g (2 * F.h)) : g ≠ F.K.zero := fun h => by
  have := hg.1
  have hh := FinCyclic.h_pos F
  cases hq : F.h with
  | zero => rw [hq] at hh; exact Nat.not_succ_le_zero 0 hh
  | succ h' =>
    rw [h, hq, show 2 * (h' + 1) = (2 * h' + 1) + 1 by lib_nat, HasseCM.pw_zero_succ] at this
    exact FinConic.one_ne_zero F this.symm

theorem pw_inj (g : R) (hg : Ord F.K g (2 * F.h)) (k l : Nat) (hkl : k < l) (hl : l < 2 * F.h) :
    Frobenius.pw F.K g k ≠ Frobenius.pw F.K g l := fun e => by
  have hg0 := g_ne_zero F g hg
  match Nat.le.dest hkl with
  | ⟨d, hd⟩ =>
    have hl' : l = k + (d + 1) := by rw [← hd]; exact (Nat.succ_add k d)
    rw [hl', HasseCM.pw_add'] at e
    have h0 : F.K.mul (Frobenius.pw F.K g k) (F.K.add (Frobenius.pw F.K g (d + 1)) (F.K.neg F.K.one)) = F.K.zero := by
      rw [F.K.distrib, ← e, mul_neg_r F.K, F.K.mul_comm _ F.K.one, F.K.one_mul, F.K.add_neg]
    cases F.nozd _ _ h0 with
    | inl h => exact pw_ne_zero F g hg0 k h
    | inr h =>
      match hg.2 (d + 1) (FinMoment.eq_of_sub_zero F _ _ h) with
      | ⟨c, hc⟩ =>
        cases c with
        | zero => rw [Nat.mul_zero] at hc; exact Nat.noConfusion hc
        | succ c =>
          have : 2 * F.h ≤ d + 1 := by rw [hc, Nat.mul_succ]; exact Nat.le_add_left _ _
          have hdl : d + 1 ≤ l := by rw [hl']; exact Nat.le_add_left _ _
          exact Nat.lt_irrefl l (Nat.lt_of_lt_of_le hl (Nat.le_trans this hdl))

theorem pows_dist (g : R) (hg : Ord F.K g (2 * F.h)) : ∀ n, n ≤ 2 * F.h → RootBound.Dist (pows F g n)
  | 0, _ => trivial
  | n + 1, hn => ⟨fun s hs => by
      match mem_pows F g s n hs with
      | ⟨k, hk, e⟩ => rw [e]; exact pw_inj F g hg k n hk (Nat.lt_of_succ_le hn),
    pows_dist g hg n (Nat.le_of_succ_le hn)⟩

theorem len_pows (g : R) : ∀ n, (pows F g n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (len_pows g n)

theorem find_mem (a : R) : ∀ l : List R, memL a l ∨ ¬ memL a l
  | [] => Or.inr (fun h => h)
  | b :: l => by
    by_cases h : a = b
    · exact Or.inl (Or.inl h)
    · cases find_mem a l with
      | inl h' => exact Or.inl (Or.inr h')
      | inr h' => exact Or.inr (fun hh => by cases hh with
        | inl e => exact h e
        | inr e => exact h' e)

/-- **Every unit is a power of the primitive root.** -/
theorem every_unit_ff (g : R) (hg : Ord F.K g (2 * F.h)) (a : R) (ha : a ≠ F.K.zero) : memL a (pows F g (2 * F.h)) := by
  have hg0 := g_ne_zero F g hg
  cases find_mem a (pows F g (2 * F.h)) with
  | inl h => exact h
  | inr h =>
    exfalso
    have hd : RootBound.Dist (a :: pows F g (2 * F.h)) := ⟨fun s hs e => h (e ▸ hs), pows_dist F g hg _ (Nat.le_refl _)⟩
    have hz : ∀ s, memL s (a :: pows F g (2 * F.h)) → s ≠ F.K.zero := fun s hs => by
      cases hs with
      | inl e => rw [e]; exact ha
      | inr e => match mem_pows F g s _ e with | ⟨k, _, e'⟩ => rw [e']; exact pw_ne_zero F g hg0 k
    have := len_le F _ hd hz
    rw [show (a :: pows F g (2 * F.h)).length = 2 * F.h + 1 from congrArg Nat.succ (len_pows F g _)] at this
    exact Nat.not_succ_le_self _ this

section Sums
variable {S : Type} (Rg : DetChain.CRing S)

theorem count_out (a : R) : ∀ l : List R, ¬ memL a l → sumK Rg (fun s => delta Rg a s) l = Rg.zero
  | [], _ => rfl
  | b :: l, h => by
    show Rg.add (delta Rg a b) (sumK Rg (fun s => delta Rg a s) l) = Rg.zero
    rw [show delta Rg a b = Rg.zero from ite_neg' _ _ (fun e => h (Or.inl e)), count_out a l (fun h' => h (Or.inr h')),
      Rg.zero_add]

theorem count_in (a : R) : ∀ l : List R, RootBound.Dist l → memL a l → sumK Rg (fun s => delta Rg a s) l = Rg.one
  | [], _, h => False.elim h
  | b :: l, hd, h => by
    show Rg.add (delta Rg a b) (sumK Rg (fun s => delta Rg a s) l) = Rg.one
    by_cases e : a = b
    · rw [show delta Rg a b = Rg.one from ite_pos' _ _ e, count_out Rg a l (fun h' => hd.1 a h' e), DetChain.add_zero']
    · cases h with
      | inl e' => exact absurd e' e
      | inr h' => rw [show delta Rg a b = Rg.zero from ite_neg' _ _ e, count_in a l hd.2 h', Rg.zero_add]

/-- **Σ_a F(a) = F(0) + Σ_k F(g^k).** -/
theorem sum_split_ff (g : R) (hg : Ord F.K g (2 * F.h)) (Fn : R → S) (hc : Complete Rg F.els) :
    sumK Rg Fn F.els = Rg.add (Fn F.K.zero) (sumK Rg Fn (pows F g (2 * F.h))) := by
  have hg0 := g_ne_zero F g hg
  have hd := pows_dist F g hg (2 * F.h) (Nat.le_refl _)
  have pt : ∀ a, Fn a = Rg.add (Rg.mul (delta Rg a F.K.zero) (Fn a))
      (sumK Rg (fun s => Rg.mul (delta Rg a s) (Fn a)) (pows F g (2 * F.h))) := fun a => by
    rw [← sumK_mul, ← DetChain.right_distrib]
    by_cases ha : a = F.K.zero
    · rw [show delta Rg a F.K.zero = Rg.one from ite_pos' _ _ ha,
        count_out Rg a _ (fun h => by
          match mem_pows F g a _ h with
          | ⟨k, _, e⟩ => exact pw_ne_zero F g hg0 k (e.symm.trans ha)),
        DetChain.add_zero', Rg.one_mul]
    · rw [show delta Rg a F.K.zero = Rg.zero from ite_neg' _ _ ha, count_in Rg a _ hd (every_unit_ff F g hg a ha),
        Rg.zero_add, Rg.one_mul]
  rw [sumK_ext Rg _ _ pt, sumK_add, pick Rg _ hc Fn F.K.zero, sumK_swap]
  congr 1
  exact sumK_ext Rg _ _ (fun s => pick Rg _ hc Fn s) _

end Sums

end FinDLog

#print axioms FinDLog.sumN_add
#print axioms FinDLog.sumN_le
#print axioms FinDLog.cnt_eq_sumN
#print axioms FinDLog.cnt_els
#print axioms FinDLog.sumN_cnt
#print axioms FinDLog.cnt_le_one_of_dist
#print axioms FinDLog.len_le
#print axioms FinDLog.pw_ne_zero
#print axioms FinDLog.mem_pows
#print axioms FinDLog.g_ne_zero
#print axioms FinDLog.pw_inj
#print axioms FinDLog.pows_dist
#print axioms FinDLog.len_pows
#print axioms FinDLog.find_mem
#print axioms FinDLog.every_unit_ff
#print axioms FinDLog.count_out
#print axioms FinDLog.count_in
#print axioms FinDLog.sum_split_ff
