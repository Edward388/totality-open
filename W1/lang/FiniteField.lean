/-
  lang/FiniteField — T43, cycle 3 (GL1 over a general number field): x^q = x in every finite field.

  For a residue field O_F/p with q = Np elements, Frob_p = (x ↦ x^q) fixes every element; with
  Frobenius.frob_add this makes Frob_p a field automorphism of O_L/P over O_F/p.

    prodL_perm      products over two lists with the same multiplicities are equal
    cnt_map         multiplicities of a list mapped by a bijection
    unit_pow        for a unit x of a finite field whose nonzero elements are listed once each
                    (n of them): x^n = 1  (Lagrange, by permuting the product of all units)
    fermat_field    x^(n+1) = x for every x, i.e. x^q = x with q = n + 1

  Lean 4 core only, proofs by hand, no axioms.
-/
import W1.DetChain
import W1.lang.Frobenius

namespace FiniteField

open Frobenius

variable {R : Type} [DecidableEq R] (K : DetChain.CRing R)

def prodL : List R → R
  | [] => K.one
  | a :: l => K.mul a (prodL l)

def cnt (z : R) : List R → Nat
  | [] => 0
  | a :: l => (if a = z then 1 else 0) + cnt z l

/-- Remove the first occurrence. -/
def erase1 (z : R) : List R → List R
  | [] => []
  | a :: l => if a = z then l else a :: erase1 z l

theorem ite_t {α : Type} {c : Prop} [d : Decidable c] (a b : α) (h : c) : @ite α c d a b = a := by
  cases d with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

theorem ite_f {α : Type} {c : Prop} [d : Decidable c] (a b : α) (h : ¬ c) : @ite α c d a b = b := by
  cases d with
  | isTrue hc => exact absurd hc h
  | isFalse _ => rfl

/-- If `z` occurs in `l`, then `prod l = z · prod (erase1 z l)`. -/
theorem prod_erase (z : R) : ∀ l : List R, 0 < cnt z l → prodL K l = K.mul z (prodL K (erase1 z l))
  | [], h => absurd h (Nat.lt_irrefl 0)
  | a :: l, h => by
    by_cases ha : a = z
    · show K.mul a (prodL K l) = K.mul z (prodL K (erase1 z (a :: l)))
      show _ = K.mul z (prodL K (if a = z then l else a :: erase1 z l))
      rw [ite_t _ _ ha, ha]
    · have h' : 0 < cnt z l := by
        have e : cnt z (a :: l) = 0 + cnt z l := by
          show (if a = z then 1 else 0) + cnt z l = 0 + cnt z l
          rw [ite_f _ _ ha]
        rw [e, Nat.zero_add] at h
        exact h
      show K.mul a (prodL K l) = K.mul z (prodL K (if a = z then l else a :: erase1 z l))
      rw [ite_f _ _ ha]
      show K.mul a (prodL K l) = K.mul z (K.mul a (prodL K (erase1 z l)))
      rw [prod_erase z l h', ← K.mul_assoc, K.mul_comm a z, K.mul_assoc]

theorem cnt_erase_same (z : R) : ∀ l : List R, 0 < cnt z l → cnt z (erase1 z l) + 1 = cnt z l
  | [], h => absurd h (Nat.lt_irrefl 0)
  | a :: l, h => by
    by_cases ha : a = z
    · show cnt z (if a = z then l else a :: erase1 z l) + 1 = (if a = z then 1 else 0) + cnt z l
      rw [ite_t _ _ ha, ite_t (1 : Nat) 0 ha, Nat.add_comm]
    · have h' : 0 < cnt z l := by
        have e : cnt z (a :: l) = 0 + cnt z l := by
          show (if a = z then 1 else 0) + cnt z l = 0 + cnt z l
          rw [ite_f _ _ ha]
        rw [e, Nat.zero_add] at h
        exact h
      show cnt z (if a = z then l else a :: erase1 z l) + 1 = (if a = z then 1 else 0) + cnt z l
      rw [ite_f _ _ ha, ite_f (1 : Nat) 0 ha]
      show (if a = z then 1 else 0) + cnt z (erase1 z l) + 1 = 0 + cnt z l
      rw [ite_f (1 : Nat) 0 ha, Nat.zero_add, Nat.zero_add, cnt_erase_same z l h']

theorem cnt_erase_other (z w : R) (hzw : w ≠ z) : ∀ l : List R, cnt w (erase1 z l) = cnt w l
  | [] => rfl
  | a :: l => by
    by_cases ha : a = z
    · show cnt w (if a = z then l else a :: erase1 z l) = (if a = w then 1 else 0) + cnt w l
      rw [ite_t _ _ ha]
      have : ¬ a = w := fun h => hzw (h ▸ ha)
      rw [ite_f (1 : Nat) 0 this, Nat.zero_add]
    · show cnt w (if a = z then l else a :: erase1 z l) = (if a = w then 1 else 0) + cnt w l
      rw [ite_f _ _ ha]
      show (if a = w then 1 else 0) + cnt w (erase1 z l) = _
      rw [cnt_erase_other z w hzw l]

/-- **Products are invariant under permutation** (equal multiplicities). -/
theorem prodL_perm : ∀ (l l' : List R), (∀ z, cnt z l = cnt z l') → prodL K l = prodL K l'
  | [], l', h => by
    cases l' with
    | nil => rfl
    | cons b l' =>
      have := h b
      have e : cnt b (b :: l') = 1 + cnt b l' := by
        show (if b = b then 1 else 0) + cnt b l' = 1 + cnt b l'
        rw [ite_t (1 : Nat) 0 rfl]
      rw [e] at this
      exact absurd this (fun h0 => Nat.noConfusion (h0.trans (Nat.add_comm 1 _)))
  | a :: l, l', h => by
    have hpos : 0 < cnt a l' := by
      rw [← h a]
      show 0 < (if a = a then 1 else 0) + cnt a l
      rw [ite_t (1 : Nat) 0 rfl, Nat.add_comm]
      exact Nat.succ_pos _
    rw [prod_erase K a l' hpos]
    show K.mul a (prodL K l) = _
    have hrest : ∀ z, cnt z l = cnt z (erase1 a l') := fun z => by
      by_cases hz : z = a
      · rw [hz]
        have e1 := cnt_erase_same a l' hpos
        have e2 : cnt a (a :: l) = 1 + cnt a l := by
          show (if a = a then 1 else 0) + cnt a l = 1 + cnt a l
          rw [ite_t (1 : Nat) 0 rfl]
        rw [← h a, e2, Nat.add_comm] at e1
        have e3 : cnt a (erase1 a l') + 1 = cnt a l + 1 := by
          rw [Nat.add_comm (cnt a (erase1 a l')) 1, Nat.add_comm (cnt a l) 1]; exact e1
        exact (Nat.succ.inj e3).symm
      · rw [cnt_erase_other a z hz l']
        have e2 : cnt z (a :: l) = 0 + cnt z l := by
          show (if a = z then 1 else 0) + cnt z l = 0 + cnt z l
          rw [ite_f (1 : Nat) 0 (fun e => hz e.symm)]
        rw [← h z, e2, Nat.zero_add]
    rw [prodL_perm l (erase1 a l') hrest]

/-- Multiplicities of a mapped list, for a bijection `f` with inverse `g`. -/
theorem cnt_map (f g : R → R) (hgf : ∀ x, g (f x) = x) (hfg : ∀ y, f (g y) = y) (z : R) :
    ∀ l : List R, cnt z (l.map f) = cnt (g z) l
  | [] => rfl
  | a :: l => by
    show (if f a = z then 1 else 0) + cnt z (l.map f) = (if a = g z then 1 else 0) + cnt (g z) l
    rw [cnt_map f g hgf hfg z l]
    by_cases ha : a = g z
    · rw [ite_t (1 : Nat) 0 ha, ite_t (1 : Nat) 0 (by rw [ha, hfg])]
    · rw [ite_f (1 : Nat) 0 ha, ite_f (1 : Nat) 0 (fun e => ha (by rw [← e, hgf]))]

omit [DecidableEq R] in
theorem prod_map_mul (x : R) : ∀ l : List R, prodL K (l.map (K.mul x)) = K.mul (pw K x l.length) (prodL K l)
  | [] => (K.one_mul K.one).symm
  | a :: l => by
    show K.mul (K.mul x a) (prodL K (l.map (K.mul x))) = K.mul (K.mul (pw K x l.length) x) (K.mul a (prodL K l))
    rw [prod_map_mul x l, K.mul_assoc, ← K.mul_assoc a, K.mul_comm a (pw K x l.length), K.mul_assoc,
      ← K.mul_assoc x, K.mul_comm x (pw K x l.length), K.mul_assoc]

/-- **Lagrange for the units of a finite field.** `us` lists every nonzero element exactly once;
    `inv` is a two-sided inverse on nonzero elements; the ring has no zero divisors. -/
theorem unit_pow (hK : DetChain.NoZD K) (inv : R → R) (hinv : ∀ x, x ≠ K.zero → K.mul (inv x) x = K.one)
    (us : List R) (hus : ∀ z, cnt z us = if z = K.zero then 0 else 1)
    (hnz : ∀ z, 0 < cnt z us → z ≠ K.zero) (hone : K.one ≠ K.zero)
    (x : R) (hx : x ≠ K.zero) : pw K x us.length = K.one := by
  have hxinv : ∀ y, K.mul x (K.mul (inv x) y) = y := fun y => by
    rw [← K.mul_assoc, K.mul_comm x (inv x), hinv x hx, K.one_mul]
  have hinvx : ∀ y, K.mul (inv x) (K.mul x y) = y := fun y => by
    rw [← K.mul_assoc, hinv x hx, K.one_mul]
  -- x·u ranges over the units as u does
  have hperm : ∀ z, cnt z (us.map (K.mul x)) = cnt z us := fun z => by
    rw [cnt_map (K.mul x) (K.mul (inv x)) hinvx hxinv z us, hus, hus]
    by_cases hz : z = K.zero
    · rw [ite_t (0 : Nat) 1 hz]
      have : K.mul (inv x) z = K.zero := by rw [hz]; exact DetChain.mul_zero K _
      rw [ite_t (0 : Nat) 1 this]
    · rw [ite_f (0 : Nat) 1 hz]
      have : ¬ K.mul (inv x) z = K.zero := fun h0 => by
        apply hz
        have := congrArg (K.mul x) h0
        rw [hxinv, DetChain.mul_zero] at this
        exact this
      rw [ite_f (0 : Nat) 1 this]
  have e := prodL_perm K _ _ hperm
  rw [prod_map_mul] at e
  -- P = prod us ≠ 0
  have hP : ∀ l : List R, (∀ z, 0 < cnt z l → z ≠ K.zero) → prodL K l ≠ K.zero := by
    intro l
    induction l with
    | nil => intro _; exact hone
    | cons a l ih =>
      intro hl h0
      have ha : a ≠ K.zero := hl a (by
        show 0 < (if a = a then 1 else 0) + cnt a l
        rw [ite_t (1 : Nat) 0 rfl, Nat.add_comm]; exact Nat.succ_pos _)
      have hl' : ∀ z, 0 < cnt z l → z ≠ K.zero := fun z hz => hl z (by
        show 0 < (if a = z then 1 else 0) + cnt z l
        exact Nat.lt_of_lt_of_le hz (Nat.le_add_left _ _))
      cases hK a (prodL K l) h0 with
      | inl h => exact ha h
      | inr h => exact ih hl' h
  -- x^n P = P, so (x^n - 1) P = 0
  have e2 : K.mul (K.add (pw K x us.length) (K.neg K.one)) (prodL K us) = K.zero := by
    rw [DetChain.right_distrib, e, DetChain.neg_mul_left, K.one_mul, K.add_neg]
  cases hK _ _ e2 with
  | inl h =>
    have this : K.add (K.add (pw K x us.length) (K.neg K.one)) K.one = K.add K.zero K.one :=
      congrArg (fun t => K.add t K.one) h
    show pw K x us.length = K.one
    rw [K.add_assoc, DetChain.add_neg' K K.one, DetChain.add_zero', K.zero_add] at this
    exact this
  | inr h => exact absurd h (hP us hnz)

/-- **x^q = x in a finite field** (q = n + 1 elements, `us` the n nonzero ones): the Frobenius
    x ↦ x^q of the residue field O_F/p (q = Np) is the identity. -/
theorem fermat_field (hK : DetChain.NoZD K) (inv : R → R) (hinv : ∀ x, x ≠ K.zero → K.mul (inv x) x = K.one)
    (us : List R) (hus : ∀ z, cnt z us = if z = K.zero then 0 else 1)
    (hnz : ∀ z, 0 < cnt z us → z ≠ K.zero) (hone : K.one ≠ K.zero) (x : R) :
    pw K x (us.length + 1) = x := by
  by_cases hx : x = K.zero
  · rw [hx]; exact DetChain.mul_zero K _
  · show K.mul (pw K x us.length) x = x
    rw [unit_pow K hK inv hinv us hus hnz hone x hx, K.one_mul]

end FiniteField

#print axioms FiniteField.ite_t
#print axioms FiniteField.ite_f
#print axioms FiniteField.prod_erase
#print axioms FiniteField.cnt_erase_same
#print axioms FiniteField.cnt_erase_other
#print axioms FiniteField.prodL_perm
#print axioms FiniteField.cnt_map
#print axioms FiniteField.prod_map_mul
#print axioms FiniteField.unit_pow
#print axioms FiniteField.fermat_field
