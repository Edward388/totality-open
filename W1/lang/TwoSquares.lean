/-
  lang/TwoSquares — T43, cycle 26: Fermat's two squares theorem: every prime p ≡ 1 (mod 4) is a² + b².

  The split primes of ℤ[i] (lang/GaussSplit) are norms: p = N(a + bi). Assembled from
    isqrt          ∀ n, ∃ k, k² ≤ n < (k+1)²
    not_square     a prime is not a square, so p < (k+1)² strictly
    grid, dist_grid, len_grid, mem_grid   the (k+1)² points (a, b) with a, b ≤ k, pairwise distinct
    Pigeon.collision                      two of them have equal (a + y b) mod p
    Thue.thue_core                        then p = u² + v²
    two_squares    p = 4j + 5 prime  ⇒  ∃ u v, u² + v² = p
  With GaussSplit: an odd prime is a sum of two squares iff p ≡ 1 (mod 4) (the converse: squares are 0, 1 mod 4).
  This is the norm form of the Hecke character of ℚ(i) at split primes, ψ(π) = ±(u + vi), behind a_p = ±2u for the
  CM form of y² = x³ − x.

  Lean 4 core only, proofs by hand, no axioms.
-/
import W1.lang.Thue
import W1.lang.Pigeon
import W1.lang.GaussSplit

namespace TwoSquares

open FTAChain ZMod YMChain Pigeon

theorem isqrt : ∀ n, ∃ k, k * k ≤ n ∧ n < (k + 1) * (k + 1)
  | 0 => ⟨0, Nat.le_refl 0, Nat.zero_lt_one⟩
  | n + 1 =>
    match isqrt n with
    | ⟨k, h1, h2⟩ =>
      match Nat.lt_or_ge (n + 1) ((k + 1) * (k + 1)) with
      | Or.inl h => ⟨k, Nat.le_trans h1 (Nat.le_succ n), h⟩
      | Or.inr h => by
        refine ⟨k + 1, h, ?_⟩
        have a : n + 1 ≤ (k + 1) * (k + 1) := Nat.succ_le_of_lt h2
        have b : (k + 1) * (k + 1) ≤ (k + 1 + 1) * (k + 1) := Nat.mul_le_mul_right (k + 1) (Nat.le_succ (k + 1))
        have c : (k + 1 + 1) * (k + 1) < (k + 1 + 1) * (k + 1) + (k + 1 + 1) :=
          Nat.lt_add_of_pos_right (Nat.zero_lt_succ _)
        show n + 1 < (k + 1 + 1) * (k + 1) + (k + 1 + 1)
        exact Nat.lt_of_le_of_lt (Nat.le_trans a b) c

theorem not_square (m k : Nat) (hm : 1 ≤ m) (hpr : ∀ d, Dv d (m + 1) → d = 1 ∨ d = m + 1)
    (e : (k + 1) * (k + 1) = m + 1) : False := by
  cases hpr (k + 1) ⟨k + 1, e.symm⟩ with
  | inl h =>
    rw [h] at e
    have : m = 0 := Nat.succ.inj e.symm
    rw [this] at hm
    exact Nat.not_succ_le_zero 0 hm
  | inr h =>
    rw [h] at e
    have e1 : (m + 1) * (m + 1) = (m + 1) * 1 := e.trans (Nat.mul_one _).symm
    have := Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ m) e1
    have : m = 0 := Nat.succ.inj this
    rw [this] at hm
    exact Nat.not_succ_le_zero 0 hm

def rngL : Nat → List Nat
  | 0 => []
  | n + 1 => rngL n ++ [n]

theorem len_app {A : Type} : ∀ l l' : List A, (l ++ l').length = l.length + l'.length
  | [], l' => (Nat.zero_add _).symm
  | _ :: l, l' => by
    show Nat.succ (l ++ l').length = Nat.succ l.length + l'.length
    rw [len_app l l', Nat.succ_add]

theorem mem_app {A : Type} (r : A) : ∀ l l' : List A, memL r (l ++ l') → memL r l ∨ memL r l'
  | [], _, h => Or.inr h
  | _ :: l, l', h => by
    cases h with
    | inl e => exact Or.inl (Or.inl e)
    | inr e =>
      cases mem_app r l l' e with
      | inl h' => exact Or.inl (Or.inr h')
      | inr h' => exact Or.inr h'

theorem dist_app {A : Type} : ∀ l l' : List A, Dist l → Dist l' → (∀ x y, memL x l → memL y l' → x ≠ y) →
    Dist (l ++ l')
  | [], _, _, h', _ => h'
  | a :: l, l', hd, hd', hx => ⟨fun s hs => by
      cases mem_app s l l' hs with
      | inl h => exact hd.1 s h
      | inr h => exact fun e => hx a s (Or.inl rfl) h e.symm,
    dist_app l l' hd.2 hd' (fun x y hx' hy => hx x y (Or.inr hx') hy)⟩

theorem mem_rngL (x : Nat) : ∀ n, memL x (rngL n) → x < n
  | 0, h => False.elim h
  | n + 1, h => by
    cases mem_app x (rngL n) [n] h with
    | inl h' => exact Nat.lt_succ_of_lt (mem_rngL x n h')
    | inr h' =>
      cases h' with
      | inl e => rw [e]; exact Nat.lt_succ_self n
      | inr e => exact False.elim e

theorem dist_rngL : ∀ n, Dist (rngL n)
  | 0 => trivial
  | n + 1 => dist_app (rngL n) [n] (dist_rngL n) ⟨fun _ h => False.elim h, trivial⟩
      (fun x y hx hy e => by
        cases hy with
        | inl ey => rw [e, ey] at hx; exact Nat.lt_irrefl n (mem_rngL n n hx)
        | inr ey => exact False.elim ey)

theorem len_rngL : ∀ n, (rngL n).length = n
  | 0 => rfl
  | n + 1 => by
    show (rngL n ++ [n]).length = n + 1
    rw [len_app, len_rngL n]
    rfl

def row (k1 b : Nat) : List (Nat × Nat) := (rngL k1).map (fun a => (a, b))

def grid (k1 : Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | j + 1 => grid k1 j ++ row k1 j

theorem mem_map {A B : Type} (f : A → B) (x : B) : ∀ l : List A, memL x (l.map f) → ∃ y, memL y l ∧ f y = x
  | [], h => False.elim h
  | a :: l, h => by
    cases h with
    | inl e => exact ⟨a, Or.inl rfl, e.symm⟩
    | inr e =>
      match mem_map f x l e with
      | ⟨y, hy, ey⟩ => exact ⟨y, Or.inr hy, ey⟩

theorem dist_map {A B : Type} (f : A → B) (hf : ∀ x y, f x = f y → x = y) : ∀ l : List A, Dist l → Dist (l.map f)
  | [], _ => trivial
  | a :: l, hd => ⟨fun s hs e => match mem_map f s l hs with
      | ⟨y, hy, ey⟩ => hd.1 y hy (hf y a (ey.trans e)),
    dist_map f hf l hd.2⟩

theorem mem_row (k1 b : Nat) (x : Nat × Nat) (h : memL x (row k1 b)) : x.1 < k1 ∧ x.2 = b :=
  match mem_map (fun a => (a, b)) x (rngL k1) h with
  | ⟨a, ha, ea⟩ => by rw [← ea]; exact ⟨mem_rngL a k1 ha, rfl⟩

theorem mem_grid (k1 : Nat) (x : Nat × Nat) : ∀ j, memL x (grid k1 j) → x.1 < k1 ∧ x.2 < j
  | 0, h => False.elim h
  | j + 1, h => by
    cases mem_app x (grid k1 j) (row k1 j) h with
    | inl h' =>
      have := mem_grid k1 x j h'
      exact ⟨this.1, Nat.lt_succ_of_lt this.2⟩
    | inr h' =>
      have := mem_row k1 j x h'
      exact ⟨this.1, by rw [this.2]; exact Nat.lt_succ_self j⟩

theorem dist_grid (k1 : Nat) : ∀ j, Dist (grid k1 j)
  | 0 => trivial
  | j + 1 => dist_app (grid k1 j) (row k1 j) (dist_grid k1 j)
      (dist_map (fun a => (a, j)) (fun x y e => congrArg Prod.fst e) (rngL k1) (dist_rngL k1))
      (fun x y hx hy e => by
        have a := (mem_grid k1 x j hx).2
        have b := (mem_row k1 j y hy).2
        rw [e, b] at a
        exact Nat.lt_irrefl j a)

theorem len_map {A B : Type} (f : A → B) : ∀ l : List A, (l.map f).length = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (len_map f l)

theorem len_grid (k1 : Nat) : ∀ j, (grid k1 j).length = j * k1
  | 0 => (Nat.zero_mul k1).symm
  | j + 1 => by
    show (grid k1 j ++ row k1 j).length = (j + 1) * k1
    rw [len_app, len_grid k1 j, Nat.succ_mul]
    show j * k1 + ((rngL k1).map _).length = j * k1 + k1
    rw [len_map, len_rngL]

/-- **Fermat's two squares theorem** for p = 4j + 5. -/
theorem two_squares (j : Nat)
    (hpr : ∀ d, Dv d (2 * (2 * j + 1) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (2 * j + 1) + 1 + 1 + 1) :
    ∃ u v, u * u + v * v = 2 * (2 * j + 1) + 1 + 1 + 1 := by
  match GaussSplit.split_one_mod_four j hpr, isqrt (2 * (2 * j + 1) + 1 + 1) with
  | ⟨y, hy⟩, ⟨k, hk1, hk2⟩ =>
    have hk : k * k < 2 * (2 * j + 1) + 1 + 1 + 1 := Nat.lt_succ_of_le hk1
    have hlen : 2 * (2 * j + 1) + 1 + 1 + 1 < (grid (k + 1) (k + 1)).length := by
      rw [len_grid]
      exact Nat.lt_of_le_of_ne (Nat.succ_le_of_lt hk2) (fun e =>
        not_square (2 * (2 * j + 1) + 1 + 1) k (Nat.succ_le_succ (Nat.zero_le _)) hpr e.symm)
    match collision (fun x => md (2 * (2 * j + 1) + 1 + 1) (x.1 + y.val * x.2)) (2 * (2 * j + 1) + 1 + 1 + 1)
        (grid (k + 1) (k + 1)) (dist_grid (k + 1) (k + 1)) (fun x => md_lt _ _) hlen with
    | ⟨(a, b), (a', b'), hx, hx', hne, hf⟩ =>
      have ma := mem_grid (k + 1) (a, b) (k + 1) hx
      have ma' := mem_grid (k + 1) (a', b') (k + 1) hx'
      have hc : (ring (2 * (2 * j + 1) + 1 + 1)).add (mk _ a) ((ring _).mul y (mk _ b))
          = (ring (2 * (2 * j + 1) + 1 + 1)).add (mk _ a') ((ring _).mul y (mk _ b')) := by
        rw [← mk_val _ y, TwoPower.mk_mul, TwoPower.mk_mul, PrimeOneModQ.mk_add, PrimeOneModQ.mk_add]
        exact Subtype.ext hf
      exact Thue.thue_core (2 * (2 * j + 1) + 1 + 1) y hy k a b a' b' hk (Nat.le_of_lt_succ ma.1) (Nat.le_of_lt_succ ma.2)
          (Nat.le_of_lt_succ ma'.1) (Nat.le_of_lt_succ ma'.2) hne hc

end TwoSquares

#print axioms TwoSquares.isqrt
#print axioms TwoSquares.not_square
#print axioms TwoSquares.len_app
#print axioms TwoSquares.mem_app
#print axioms TwoSquares.dist_app
#print axioms TwoSquares.mem_rngL
#print axioms TwoSquares.dist_rngL
#print axioms TwoSquares.len_rngL
#print axioms TwoSquares.mem_map
#print axioms TwoSquares.dist_map
#print axioms TwoSquares.mem_row
#print axioms TwoSquares.mem_grid
#print axioms TwoSquares.dist_grid
#print axioms TwoSquares.len_map
#print axioms TwoSquares.len_grid
#print axioms TwoSquares.two_squares
