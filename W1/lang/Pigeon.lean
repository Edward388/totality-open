/-
  lang/Pigeon — T43, cycle 24: the pigeonhole principle, toward Thue's lemma and p = a² + b² for split p.

    Dist, rmv          pairwise distinct lists; removal of one value
    rmv_lt, rmv_dist   removing m from a list of values < m + 1 leaves values < m, still distinct
    len_rmv            a distinct list loses at most one element when m is removed
    pigeonhole         a distinct list of naturals below m has length ≤ m
    collision          for a list of distinct points and f with values < m: if the list is longer than m, two
                       different points have the same value
  Used next: Thue's lemma (pairs (a, b) ∈ [0, k]², (k+1)² > p, f(a, b) = (a + y b) mod p) and Fermat's two squares
  theorem, the norm form of the split primes of ℤ[i] (lang/GaussSplit).

  Lean 4 core only, proofs by hand, no axioms.
-/
import W1.FiniteRecChain

namespace Pigeon

open YMChain FiniteRecChain

def Dist {A : Type} : List A → Prop
  | [] => True
  | r :: rs => (∀ s, memL s rs → s ≠ r) ∧ Dist rs

def rmv (m : Nat) : List Nat → List Nat
  | [] => []
  | a :: l => if a = m then rmv m l else a :: rmv m l

theorem mem_rmv (m x : Nat) : ∀ l, memL x (rmv m l) → memL x l ∧ x ≠ m
  | [], h => False.elim h
  | a :: l, h => by
    by_cases ha : a = m
    · have h' : memL x (rmv m l) := by
        have e : rmv m (a :: l) = rmv m l := ite_pos' _ _ ha
        rw [e] at h; exact h
      have := mem_rmv m x l h'
      exact ⟨Or.inr this.1, this.2⟩
    · have e : rmv m (a :: l) = a :: rmv m l := ite_neg' _ _ ha
      rw [e] at h
      cases h with
      | inl hx => exact ⟨Or.inl hx, fun e' => ha (hx ▸ e')⟩
      | inr hx =>
        have := mem_rmv m x l hx
        exact ⟨Or.inr this.1, this.2⟩

theorem rmv_dist (m : Nat) : ∀ l, Dist l → Dist (rmv m l)
  | [], _ => trivial
  | a :: l, hd => by
    by_cases ha : a = m
    · have e : rmv m (a :: l) = rmv m l := ite_pos' _ _ ha
      rw [e]; exact rmv_dist m l hd.2
    · have e : rmv m (a :: l) = a :: rmv m l := ite_neg' _ _ ha
      rw [e]
      exact ⟨fun s hs => hd.1 s (mem_rmv m s l hs).1, rmv_dist m l hd.2⟩

theorem rmv_absent (m : Nat) : ∀ l, (∀ s, memL s l → s ≠ m) → (rmv m l).length = l.length
  | [], _ => rfl
  | a :: l, h => by
    have ha : ¬ a = m := h a (Or.inl rfl)
    have e : rmv m (a :: l) = a :: rmv m l := ite_neg' _ _ ha
    rw [e]
    exact congrArg Nat.succ (rmv_absent m l (fun s hs => h s (Or.inr hs)))

theorem len_rmv (m : Nat) : ∀ l, Dist l → l.length ≤ (rmv m l).length + 1
  | [], _ => Nat.zero_le _
  | a :: l, hd => by
    by_cases ha : a = m
    · have e : rmv m (a :: l) = rmv m l := ite_pos' _ _ ha
      rw [e, rmv_absent m l (fun s hs e' => hd.1 s hs (e'.trans ha.symm))]
      exact Nat.le_refl _
    · have e : rmv m (a :: l) = a :: rmv m l := ite_neg' _ _ ha
      rw [e]
      exact Nat.succ_le_succ (len_rmv m l hd.2)

/-- **Pigeonhole.** -/
theorem pigeonhole : ∀ (m : Nat) (l : List Nat), Dist l → (∀ x, memL x l → x < m) → l.length ≤ m
  | 0, [], _, _ => Nat.le_refl 0
  | 0, a :: _, _, h => absurd (h a (Or.inl rfl)) (Nat.not_lt_zero a)
  | m + 1, l, hd, h => by
    have hr := pigeonhole m (rmv m l) (rmv_dist m l hd) (fun x hx => by
      have hx' := mem_rmv m x l hx
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (h x hx'.1)) with
      | inl h' => exact h'
      | inr h' => exact absurd h' hx'.2)
    exact Nat.le_trans (len_rmv m l hd) (Nat.succ_le_succ hr)

theorem find_eq {A : Type} (f : A → Nat) (v : Nat) : ∀ l : List A, (∃ y, memL y l ∧ f y = v) ∨ (∀ y, memL y l → f y ≠ v)
  | [] => Or.inr (fun _ h => False.elim h)
  | a :: l => by
    by_cases ha : f a = v
    · exact Or.inl ⟨a, Or.inl rfl, ha⟩
    · cases find_eq f v l with
      | inl h =>
        match h with
        | ⟨y, hy, e⟩ => exact Or.inl ⟨y, Or.inr hy, e⟩
      | inr h =>
        exact Or.inr (fun y hy => by
          cases hy with
          | inl e => rw [e]; exact ha
          | inr e => exact h y e)

theorem mem_map' {A : Type} (f : A → Nat) (x : Nat) : ∀ l : List A, memL x (l.map f) → ∃ y, memL y l ∧ f y = x
  | [], h => False.elim h
  | a :: l, h => by
    cases h with
    | inl e => exact ⟨a, Or.inl rfl, e.symm⟩
    | inr e =>
      match mem_map' f x l e with
      | ⟨y, hy, ey⟩ => exact ⟨y, Or.inr hy, ey⟩

theorem len_map' {A B : Type} (f : A → B) : ∀ l : List A, (l.map f).length = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (len_map' f l)

/-- Either `f` is injective on the list, or two different points collide. -/
theorem dist_or_collide {A : Type} (f : A → Nat) : ∀ l : List A, Dist l →
    Dist (l.map f) ∨ ∃ x y, memL x l ∧ memL y l ∧ x ≠ y ∧ f x = f y
  | [], _ => Or.inl trivial
  | a :: l, hd => by
    cases find_eq f (f a) l with
    | inl h =>
      match h with
      | ⟨y, hy, e⟩ => exact Or.inr ⟨a, y, Or.inl rfl, Or.inr hy, fun e' => hd.1 y hy e'.symm, e.symm⟩
    | inr h =>
      cases dist_or_collide f l hd.2 with
      | inl hm =>
        exact Or.inl ⟨fun s hs => match mem_map' f s l hs with
          | ⟨y, hy, ey⟩ => fun e => h y hy (ey.trans e), hm⟩
      | inr hc =>
        match hc with
        | ⟨x, y, hx, hy, hxy, e⟩ => exact Or.inr ⟨x, y, Or.inr hx, Or.inr hy, hxy, e⟩

/-- **Collision.** More distinct points than values: two different points have the same value. -/
theorem collision {A : Type} (f : A → Nat) (m : Nat) (l : List A) (hd : Dist l) (hf : ∀ x, f x < m)
    (hlen : m < l.length) : ∃ x y, memL x l ∧ memL y l ∧ x ≠ y ∧ f x = f y := by
  cases dist_or_collide f l hd with
  | inl hm =>
    have := pigeonhole m (l.map f) hm (fun x hx => match mem_map' f x l hx with
      | ⟨y, _, ey⟩ => ey ▸ hf y)
    rw [len_map'] at this
    exact absurd hlen (Nat.not_lt_of_le this)
  | inr h => exact h

end Pigeon

#print axioms Pigeon.mem_rmv
#print axioms Pigeon.rmv_dist
#print axioms Pigeon.rmv_absent
#print axioms Pigeon.len_rmv
#print axioms Pigeon.pigeonhole
#print axioms Pigeon.find_eq
#print axioms Pigeon.mem_map'
#print axioms Pigeon.len_map'
#print axioms Pigeon.dist_or_collide
#print axioms Pigeon.collision
