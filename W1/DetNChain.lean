/-
  DetNChain.lean
  det d ≠ 0 ⇒ injective, for every n (T21).

  Lean 4 core plus DetChain (the commutative ring `CRing` and its lemmas).
  Proofs are hand-written rewriting; no omega / simp / ring / decide /
  norm_num / linarith. The list lemmas of the core library that use `propext`
  are re-proved here by hand.

  A matrix is a list of columns; a column is a function `Nat → R` (row ↦ entry).
  The determinant is the Laplace expansion along row 0, built by hand:
    det 0 cs       = 1
    det (n+1) cs   = Σ_j (-1)^j · cs_j(0) · det n (cs without column j, rows shifted up)
  The sum is a walk over the list (`lapS pre rest suf`): `pre` are the columns
  already passed, `rest` those still to come, and `suf` a fixed tail.

  Proved here:
    list lemmas      app_nil', app_assoc', map_app', len_app', len_map'
    ring lemmas      neg_zero', neg_add', mul_neg', sgn_*
    lapS_split       the walk over xs ++ ys splits
    lapS_vanish      a walk whose minors all vanish is 0
    det_adj          two equal adjacent columns ⇒ det = 0
    det_add, det_smul  det is additive and homogeneous in every column
    det_swap         exchanging adjacent columns changes the sign
    det_eq_cols      two equal columns anywhere ⇒ det = 0
    det_congr        det only sees rows < n
    det_comb         det (… , Σ_k x_k c_k , …) = Σ_k x_k det (…, c_k, …)
    kernel_trivial   **det A ≠ 0 and A x = 0 ⇒ x = 0**, every n, over a ring
                     without zero divisors
-/
import W1.DetChain

namespace DetN
open DetChain

/-! ## Lists, by hand -/

theorem app_nil' {A : Type} : ∀ l : List A, l ++ [] = l
  | [] => rfl
  | a :: l => congrArg (List.cons a) (app_nil' l)

theorem app_assoc' {A : Type} : ∀ a b c : List A, (a ++ b) ++ c = a ++ (b ++ c)
  | [], _, _ => rfl
  | x :: a, b, c => congrArg (List.cons x) (app_assoc' a b c)

theorem map_app' {A B : Type} (f : A → B) : ∀ a b : List A, (a ++ b).map f = a.map f ++ b.map f
  | [], _ => rfl
  | x :: a, b => congrArg (List.cons (f x)) (map_app' f a b)

theorem len_app' {A : Type} : ∀ a b : List A, (a ++ b).length = a.length + b.length
  | [], b => (Nat.zero_add b.length).symm
  | _ :: a, b => by
    show (a ++ b).length + 1 = a.length + 1 + b.length
    rw [len_app' a b, Nat.add_right_comm]

theorem len_map' {A B : Type} (f : A → B) : ∀ a : List A, (a.map f).length = a.length
  | [] => rfl
  | _ :: a => congrArg (· + 1) (len_map' f a)

section Det
variable {R : Type} (K : CRing R)

/-! ## Ring lemmas -/

theorem neg_zero' : K.neg K.zero = K.zero :=
  (neg_unique K K.zero K.zero (K.zero_add K.zero)).symm

theorem neg_add' (x y : R) : K.neg (K.add x y) = K.add (K.neg x) (K.neg y) := by
  apply Eq.symm
  apply neg_unique
  rw [add_mid4, add_neg', add_neg', K.zero_add]

theorem mul_neg' (a x : R) : K.mul a (K.neg x) = K.neg (K.mul a x) := by
  rw [K.mul_comm, neg_mul_left, K.mul_comm]

/-- `(-1)^k · x`. -/
def sgn : Nat → R → R
  | 0, x => x
  | k + 1, x => K.neg (sgn k x)

theorem sgn_zero : ∀ k, sgn K k K.zero = K.zero
  | 0 => rfl
  | k + 1 => by
    show K.neg (sgn K k K.zero) = K.zero
    rw [sgn_zero k, neg_zero']

theorem sgn_add : ∀ k (x y : R), sgn K k (K.add x y) = K.add (sgn K k x) (sgn K k y)
  | 0, _, _ => rfl
  | k + 1, x, y => by
    show K.neg (sgn K k (K.add x y)) = K.add (K.neg (sgn K k x)) (K.neg (sgn K k y))
    rw [sgn_add k, neg_add']

theorem sgn_mul : ∀ k (a x : R), sgn K k (K.mul a x) = K.mul a (sgn K k x)
  | 0, _, _ => rfl
  | k + 1, a, x => by
    show K.neg (sgn K k (K.mul a x)) = K.mul a (K.neg (sgn K k x))
    rw [sgn_mul k, mul_neg']

/-! ## The determinant -/

/-- Drop row 0: the column read from row 1 on. -/
def shc (c : Nat → R) : Nat → R := fun r => c (r + 1)

/-- The Laplace walk. -/
def lapS (D : List (Nat → R) → R) : List (Nat → R) → List (Nat → R) → List (Nat → R) → R
  | _, [], _ => K.zero
  | pre, c :: cs, suf =>
    K.add (sgn K pre.length (K.mul (c 0) (D ((pre ++ (cs ++ suf)).map shc)))) (lapS D (pre ++ [c]) cs suf)

/-- The determinant, by expansion along row 0 (fuel `n` = size). -/
def det : Nat → List (Nat → R) → R
  | 0, _ => K.one
  | n + 1, cs => lapS K (det n) [] cs []

theorem det_succ (n : Nat) (cs : List (Nat → R)) : det K (n + 1) cs = lapS K (det K n) [] cs [] := rfl

theorem lapS_split (D : List (Nat → R) → R) (suf : List (Nat → R)) :
    ∀ (xs ys pre : List (Nat → R)),
      lapS K D pre (xs ++ ys) suf = K.add (lapS K D pre xs (ys ++ suf)) (lapS K D (pre ++ xs) ys suf)
  | [], ys, pre => by
    show lapS K D pre ys suf = K.add K.zero (lapS K D (pre ++ []) ys suf)
    rw [app_nil', K.zero_add]
  | x :: xs, ys, pre => by
    show K.add (sgn K pre.length (K.mul (x 0) (D ((pre ++ ((xs ++ ys) ++ suf)).map shc))))
        (lapS K D (pre ++ [x]) (xs ++ ys) suf)
      = K.add (K.add (sgn K pre.length (K.mul (x 0) (D ((pre ++ (xs ++ (ys ++ suf))).map shc))))
          (lapS K D (pre ++ [x]) xs (ys ++ suf))) (lapS K D (pre ++ (x :: xs)) ys suf)
    rw [lapS_split D suf xs ys (pre ++ [x]), app_assoc' xs ys suf, app_assoc' pre [x] xs, K.add_assoc]
    rfl

theorem len_fix (a b s m : Nat) (h : a + (b + 1) + s = m + 1) : a + b + s = m := by
  rw [← Nat.add_assoc, Nat.add_right_comm] at h
  exact Nat.succ.inj h

/-- A walk whose minors all vanish is 0. -/
theorem lapS_vanish (D : List (Nat → R) → R) (m : Nat) (suf : List (Nat → R)) :
    ∀ (xs pre : List (Nat → R)),
      (∀ zs, ((pre ++ zs) ++ suf).length = m → D (((pre ++ zs) ++ suf).map shc) = K.zero) →
      ((pre ++ xs) ++ suf).length = m + 1 → lapS K D pre xs suf = K.zero
  | [], _, _, _ => rfl
  | x :: xs, pre, H, hl => by
    have hl' : ((pre ++ xs) ++ suf).length = m := by
      rw [len_app', len_app'] at hl
      rw [len_app', len_app']
      exact len_fix _ _ _ _ hl
    have h1 : D ((pre ++ (xs ++ suf)).map shc) = K.zero := by
      rw [← app_assoc']
      exact H xs hl'
    have H' : ∀ zs, (((pre ++ [x]) ++ zs) ++ suf).length = m →
        D ((((pre ++ [x]) ++ zs) ++ suf).map shc) = K.zero := fun zs h => by
      rw [app_assoc' pre [x] zs] at h
      rw [app_assoc' pre [x] zs]
      exact H (x :: zs) h
    have hl2 : (((pre ++ [x]) ++ xs) ++ suf).length = m + 1 := by
      rw [app_assoc' pre [x] xs]
      exact hl
    show K.add (sgn K pre.length (K.mul (x 0) (D ((pre ++ (xs ++ suf)).map shc))))
      (lapS K D (pre ++ [x]) xs suf) = K.zero
    rw [h1, mul_zero, sgn_zero, lapS_vanish D m suf xs (pre ++ [x]) H' hl2, K.zero_add]

theorem reshape2 (P zs : List (Nat → R)) (u : Nat → R) :
    ((P ++ [u]) ++ [u]) ++ zs = P ++ (u :: u :: zs) := by
  rw [app_assoc' (P ++ [u]) [u] zs, app_assoc' P [u] ([u] ++ zs)]
  rfl

/-- **Two equal adjacent columns give determinant 0.** -/
theorem det_adj : ∀ (n : Nat) (P Q : List (Nat → R)) (u : Nat → R),
    (P ++ u :: u :: Q).length = n → det K n (P ++ u :: u :: Q) = K.zero
  | 0, P, Q, u, h => by
    rw [len_app'] at h
    exact absurd h (FTAChain.succ_ne_zero' _)
  | m + 1, P, Q, u, h => by
    rw [det_succ, lapS_split K (det K m) [] P (u :: u :: Q) []]
    have part1 : lapS K (det K m) [] P ((u :: u :: Q) ++ []) = K.zero := by
      apply lapS_vanish K (det K m) m ((u :: u :: Q) ++ []) P []
      · intro zs hz
        have e : (([] ++ zs) ++ ((u :: u :: Q) ++ [])).map shc
            = zs.map shc ++ (shc u :: shc u :: (Q ++ []).map shc) := map_app' shc zs _
        rw [e]
        apply det_adj m
        rw [← e, len_map']
        exact hz
      · show (P ++ ((u :: u :: Q) ++ [])).length = m + 1
        rw [app_nil']
        exact h
    have rest : lapS K (det K m) ((P ++ [u]) ++ [u]) Q [] = K.zero := by
      apply lapS_vanish K (det K m) m [] Q ((P ++ [u]) ++ [u])
      · intro zs hz
        have e : ((((P ++ [u]) ++ [u]) ++ zs) ++ []).map shc
            = P.map shc ++ (shc u :: shc u :: (zs ++ []).map shc) := by
          rw [reshape2, app_assoc', map_app']
          rfl
        rw [e]
        apply det_adj m
        rw [← e, len_map']
        exact hz
      · rw [reshape2, app_nil']
        exact h
    rw [part1, K.zero_add]
    show K.add (sgn K ([] ++ P).length (K.mul (u 0) (det K m (List.map shc (([] ++ P) ++ ((u :: Q) ++ []))))))
      (K.add (sgn K (([] ++ P) ++ [u]).length
          (K.mul (u 0) (det K m (List.map shc ((([] ++ P) ++ [u]) ++ (Q ++ []))))))
        (lapS K (det K m) ((([] ++ P) ++ [u]) ++ [u]) Q [])) = K.zero
    have hP : ([] ++ P) = P := rfl
    rw [hP, rest, add_zero', app_assoc' P [u] (Q ++ []), len_app']
    show K.add (sgn K P.length _) (K.neg (sgn K P.length _)) = K.zero
    exact K.add_neg _

/-! ## Linearity in one column -/

/-- The column `α u + β v`. -/
def clin (α : R) (u : Nat → R) (β : R) (v : Nat → R) : Nat → R :=
  fun r => K.add (K.mul α (u r)) (K.mul β (v r))

theorem len_step {A : Type} (m : Nat) (pre xs suf : List A) (x : A)
    (h : (pre ++ ((x :: xs) ++ suf)).length = m + 1) : (pre ++ (xs ++ suf)).length = m := by
  rw [len_app'] at h
  rw [len_app']
  exact Nat.succ.inj h

theorem len_col {A : Type} (P M : List A) (a b : A) : (P ++ a :: M).length = (P ++ b :: M).length := by
  rw [len_app', len_app']
  rfl

theorem lin_comb (α β a b c d : R) :
    K.add (K.add (K.mul α a) (K.mul β b)) (K.add (K.mul α c) (K.mul β d))
      = K.add (K.mul α (K.add a c)) (K.mul β (K.add b d)) := by
  rw [add_mid4, ← K.distrib, ← K.distrib]

theorem lin_zero (α β : R) : K.zero = K.add (K.mul α K.zero) (K.mul β K.zero) := by
  rw [mul_zero, mul_zero, K.zero_add]

theorem swap_mul (x α a : R) : K.mul x (K.mul α a) = K.mul α (K.mul x a) := by
  rw [← K.mul_assoc, K.mul_comm x α, K.mul_assoc]

theorem term_lin (k : Nat) (x α a β b : R) :
    sgn K k (K.mul x (K.add (K.mul α a) (K.mul β b)))
      = K.add (K.mul α (sgn K k (K.mul x a))) (K.mul β (sgn K k (K.mul x b))) := by
  rw [K.distrib, sgn_add, swap_mul K x α a, swap_mul K x β b, sgn_mul K k α (K.mul x a),
    sgn_mul K k β (K.mul x b)]

theorem term_col (k : Nat) (X α a β b : R) :
    sgn K k (K.mul (K.add (K.mul α a) (K.mul β b)) X)
      = K.add (K.mul α (sgn K k (K.mul a X))) (K.mul β (sgn K k (K.mul b X))) := by
  rw [right_distrib, K.mul_assoc α a X, K.mul_assoc β b X, sgn_add, sgn_mul K k α (K.mul a X),
    sgn_mul K k β (K.mul b X)]

/-- The walk is linear in a column of the fixed tail. -/
theorem lapS_lin_suf (D : List (Nat → R) → R) (m : Nat) (S : List (Nat → R)) (u v : Nat → R) (α β : R) :
    ∀ (xs pre : List (Nat → R)),
      (∀ zs, (pre ++ (zs ++ (clin K α u β v :: S))).length = m →
        D ((pre ++ (zs ++ (clin K α u β v :: S))).map shc)
          = K.add (K.mul α (D ((pre ++ (zs ++ (u :: S))).map shc)))
              (K.mul β (D ((pre ++ (zs ++ (v :: S))).map shc)))) →
      (pre ++ (xs ++ (clin K α u β v :: S))).length = m + 1 →
      lapS K D pre xs (clin K α u β v :: S)
        = K.add (K.mul α (lapS K D pre xs (u :: S))) (K.mul β (lapS K D pre xs (v :: S)))
  | [], _, _, _ => lin_zero K α β
  | x :: xs, pre, H, hl => by
    have H' : ∀ zs, ((pre ++ [x]) ++ (zs ++ (clin K α u β v :: S))).length = m →
        D (((pre ++ [x]) ++ (zs ++ (clin K α u β v :: S))).map shc)
          = K.add (K.mul α (D (((pre ++ [x]) ++ (zs ++ (u :: S))).map shc)))
              (K.mul β (D (((pre ++ [x]) ++ (zs ++ (v :: S))).map shc))) := fun zs h => by
      rw [app_assoc' pre [x]] at h
      rw [app_assoc' pre [x], app_assoc' pre [x], app_assoc' pre [x]]
      exact H (x :: zs) h
    have hl' : ((pre ++ [x]) ++ (xs ++ (clin K α u β v :: S))).length = m + 1 := by
      rw [app_assoc' pre [x]]
      exact hl
    show K.add (sgn K pre.length (K.mul (x 0) (D ((pre ++ (xs ++ (clin K α u β v :: S))).map shc))))
        (lapS K D (pre ++ [x]) xs (clin K α u β v :: S))
      = K.add (K.mul α (K.add (sgn K pre.length (K.mul (x 0) (D ((pre ++ (xs ++ (u :: S))).map shc))))
            (lapS K D (pre ++ [x]) xs (u :: S))))
          (K.mul β (K.add (sgn K pre.length (K.mul (x 0) (D ((pre ++ (xs ++ (v :: S))).map shc))))
            (lapS K D (pre ++ [x]) xs (v :: S))))
    rw [H xs (len_step m pre xs _ x hl), term_lin, lapS_lin_suf D m S u v α β xs (pre ++ [x]) H' hl', lin_comb]

/-- The walk is linear in a column of the passed prefix. -/
theorem lapS_lin_pre (D : List (Nat → R) → R) (m : Nat) (P suf : List (Nat → R)) (u v : Nat → R) (α β : R) :
    ∀ (xs M : List (Nat → R)),
      (∀ M zs, ((P ++ clin K α u β v :: M) ++ (zs ++ suf)).length = m →
        D (((P ++ clin K α u β v :: M) ++ (zs ++ suf)).map shc)
          = K.add (K.mul α (D (((P ++ u :: M) ++ (zs ++ suf)).map shc)))
              (K.mul β (D (((P ++ v :: M) ++ (zs ++ suf)).map shc)))) →
      ((P ++ clin K α u β v :: M) ++ (xs ++ suf)).length = m + 1 →
      lapS K D (P ++ clin K α u β v :: M) xs suf
        = K.add (K.mul α (lapS K D (P ++ u :: M) xs suf)) (K.mul β (lapS K D (P ++ v :: M) xs suf))
  | [], _, _, _ => lin_zero K α β
  | x :: xs, M, H, hl => by
    have e : ∀ w : Nat → R, (P ++ w :: M) ++ [x] = P ++ w :: (M ++ [x]) := fun w => app_assoc' P (w :: M) [x]
    have hl' : ((P ++ clin K α u β v :: (M ++ [x])) ++ (xs ++ suf)).length = m + 1 := by
      rw [← e, app_assoc' (P ++ clin K α u β v :: M) [x]]
      exact hl
    show K.add (sgn K (P ++ clin K α u β v :: M).length
          (K.mul (x 0) (D (((P ++ clin K α u β v :: M) ++ (xs ++ suf)).map shc))))
        (lapS K D ((P ++ clin K α u β v :: M) ++ [x]) xs suf)
      = K.add (K.mul α (K.add (sgn K (P ++ u :: M).length
              (K.mul (x 0) (D (((P ++ u :: M) ++ (xs ++ suf)).map shc))))
            (lapS K D ((P ++ u :: M) ++ [x]) xs suf)))
          (K.mul β (K.add (sgn K (P ++ v :: M).length
              (K.mul (x 0) (D (((P ++ v :: M) ++ (xs ++ suf)).map shc))))
            (lapS K D ((P ++ v :: M) ++ [x]) xs suf)))
    rw [H M xs (len_step m _ xs suf x hl), len_col P M (clin K α u β v) u, len_col P M v u, term_lin,
      e, e, e, lapS_lin_pre D m P suf u v α β xs (M ++ [x]) H hl', lin_comb]

/-- **The determinant is linear in every column.** -/
theorem det_lin : ∀ (n : Nat) (P Q : List (Nat → R)) (u v : Nat → R) (α β : R),
    (P ++ u :: Q).length = n →
    det K n (P ++ clin K α u β v :: Q)
      = K.add (K.mul α (det K n (P ++ u :: Q))) (K.mul β (det K n (P ++ v :: Q)))
  | 0, P, Q, u, _, _, _, h => by
    rw [len_app'] at h
    exact absurd h (FTAChain.succ_ne_zero' _)
  | m + 1, P, Q, u, v, α, β, h => by
    have hw : (P ++ clin K α u β v :: Q).length = m + 1 := (len_col P Q _ u).trans h
    rw [det_succ, det_succ, det_succ, lapS_split K (det K m) [] P (clin K α u β v :: Q) [],
      lapS_split K (det K m) [] P (u :: Q) [], lapS_split K (det K m) [] P (v :: Q) []]
    have hA := lapS_lin_suf K (det K m) m (Q ++ []) u v α β P []
      (fun zs hz => by
        have e : ∀ w : Nat → R, ([] ++ (zs ++ (w :: (Q ++ [])))).map shc
            = zs.map shc ++ (shc w :: (Q ++ []).map shc) := fun w => map_app' shc zs _
        have hu : (List.map shc zs ++ shc u :: List.map shc (Q ++ [])).length = m := by
          rw [← e u, len_map']
          exact (len_col zs (Q ++ []) u (clin K α u β v)).trans hz
        rw [e, e, e]
        exact det_lin m (zs.map shc) ((Q ++ []).map shc) (shc u) (shc v) α β hu)
      (by rw [app_nil']; exact hw)
    have hB := lapS_lin_pre K (det K m) m P [] u v α β Q []
      (fun M zs hz => by
        have e : ∀ w : Nat → R, ((P ++ w :: M) ++ (zs ++ [])).map shc
            = P.map shc ++ (shc w :: (M ++ (zs ++ [])).map shc) := fun w => by
          rw [app_assoc', map_app']
          rfl
        have hu : (List.map shc P ++ shc u :: List.map shc (M ++ (zs ++ []))).length = m := by
          rw [← e u, len_map', app_assoc']
          rw [app_assoc'] at hz
          have hz' : (P ++ clin K α u β v :: (M ++ (zs ++ []))).length = m := hz
          exact (len_col P (M ++ (zs ++ [])) u (clin K α u β v)).trans hz'
        rw [e, e, e]
        exact det_lin m (P.map shc) ((M ++ (zs ++ [])).map shc) (shc u) (shc v) α β hu)
      (by rw [app_assoc', app_nil']; exact hw)
    show K.add (lapS K (det K m) [] P (clin K α u β v :: (Q ++ [])))
        (K.add (sgn K P.length (K.mul (clin K α u β v 0) (det K m ((P ++ (Q ++ [])).map shc))))
          (lapS K (det K m) (P ++ [clin K α u β v]) Q []))
      = K.add (K.mul α (K.add (lapS K (det K m) [] P (u :: (Q ++ [])))
            (K.add (sgn K P.length (K.mul (u 0) (det K m ((P ++ (Q ++ [])).map shc))))
              (lapS K (det K m) (P ++ [u]) Q []))))
          (K.mul β (K.add (lapS K (det K m) [] P (v :: (Q ++ [])))
            (K.add (sgn K P.length (K.mul (v 0) (det K m ((P ++ (Q ++ [])).map shc))))
              (lapS K (det K m) (P ++ [v]) Q []))))
    have hc : clin K α u β v 0 = K.add (K.mul α (u 0)) (K.mul β (v 0)) := rfl
    rw [hA, hB, hc, term_col, lin_comb, lin_comb]

/-! ## det only sees rows < n -/

/-- Two lists of columns that agree on rows `< k`. -/
def PeqB (k : Nat) : List (Nat → R) → List (Nat → R) → Prop
  | [], [] => True
  | [], _ :: _ => False
  | _ :: _, [] => False
  | c :: cs, c' :: cs' => (∀ r, r < k → c r = c' r) ∧ PeqB k cs cs'

theorem peq_refl (k : Nat) : ∀ a : List (Nat → R), PeqB k a a
  | [] => trivial
  | _ :: a => ⟨fun _ _ => rfl, peq_refl k a⟩

theorem peq_app (k : Nat) : ∀ a a' b b' : List (Nat → R), PeqB k a a' → PeqB k b b' → PeqB k (a ++ b) (a' ++ b')
  | [], [], _, _, _, hb => hb
  | [], _ :: _, _, _, h, _ => False.elim h
  | _ :: _, [], _, _, h, _ => False.elim h
  | _ :: a, _ :: a', b, b', h, hb => ⟨h.1, peq_app k a a' b b' h.2 hb⟩

theorem peq_map (k : Nat) : ∀ a a' : List (Nat → R), PeqB (k + 1) a a' → PeqB k (a.map shc) (a'.map shc)
  | [], [], _ => trivial
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h
  | _ :: a, _ :: a', h => ⟨fun r hr => h.1 (r + 1) (Nat.succ_lt_succ hr), peq_map k a a' h.2⟩

theorem peq_len (k : Nat) : ∀ a a' : List (Nat → R), PeqB k a a' → a.length = a'.length
  | [], [], _ => rfl
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h
  | _ :: a, _ :: a', h => congrArg (· + 1) (peq_len k a a' h.2)

theorem lapS_congr (D : List (Nat → R) → R) (m : Nat)
    (HD : ∀ A A', PeqB (m + 1) A A' → D (A.map shc) = D (A'.map shc)) (suf suf' : List (Nat → R))
    (hs : PeqB (m + 1) suf suf') :
    ∀ xs xs' pre pre', PeqB (m + 1) pre pre' → PeqB (m + 1) xs xs' →
      lapS K D pre xs suf = lapS K D pre' xs' suf'
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, _, h => False.elim h
  | _ :: _, [], _, _, _, h => False.elim h
  | c :: cs, c' :: cs', pre, pre', hp, h => by
    show K.add (sgn K pre.length (K.mul (c 0) (D ((pre ++ (cs ++ suf)).map shc)))) (lapS K D (pre ++ [c]) cs suf)
      = K.add (sgn K pre'.length (K.mul (c' 0) (D ((pre' ++ (cs' ++ suf')).map shc))))
          (lapS K D (pre' ++ [c']) cs' suf')
    rw [peq_len _ pre pre' hp, h.1 0 (Nat.zero_lt_succ m),
      HD _ _ (peq_app _ _ _ _ _ hp (peq_app _ _ _ _ _ h.2 hs)),
      lapS_congr D m HD suf suf' hs cs cs' (pre ++ [c]) (pre' ++ [c'])
        (peq_app _ _ _ _ _ hp ⟨h.1, trivial⟩) h.2]

/-- **det n reads only rows < n.** -/
theorem det_congr : ∀ (n : Nat) (L L' : List (Nat → R)), PeqB n L L' → det K n L = det K n L'
  | 0, _, _, _ => rfl
  | m + 1, L, L', h =>
    lapS_congr K (det K m) m (fun A A' hA => det_congr m _ _ (peq_map m A A' hA)) [] [] trivial
      L L' [] [] trivial h

/-- A column that vanishes on rows `< n` gives determinant 0. -/
theorem det_zero_col (n : Nat) (P Q : List (Nat → R)) (z : Nat → R) (hl : (P ++ z :: Q).length = n)
    (hz : ∀ r, r < n → z r = K.zero) : det K n (P ++ z :: Q) = K.zero := by
  have e : det K n (P ++ z :: Q) = det K n (P ++ clin K K.zero z K.zero z :: Q) := by
    apply det_congr
    apply peq_app _ _ _ _ _ (peq_refl n P)
    refine ⟨fun r hr => ?_, peq_refl n Q⟩
    show z r = K.add (K.mul K.zero (z r)) (K.mul K.zero (z r))
    rw [zero_mul', K.zero_add, hz r hr]
  rw [e, det_lin K n P Q z z K.zero K.zero hl, zero_mul', K.zero_add]

/-! ## Alternating -/

/-- **Exchanging two adjacent columns changes the sign.** -/
theorem swap_alg (X Y : R) :
    K.add (K.mul K.one (K.add (K.mul K.one K.zero) (K.mul K.one X)))
      (K.mul K.one (K.add (K.mul K.one Y) (K.mul K.one K.zero))) = K.add X Y := by
  rw [K.one_mul (K.add (K.mul K.one K.zero) (K.mul K.one X)),
    K.one_mul (K.add (K.mul K.one Y) (K.mul K.one K.zero)), K.one_mul K.zero, K.one_mul X, K.one_mul Y,
    K.zero_add, add_zero']

theorem det_swap (n : Nat) (P Q : List (Nat → R)) (u v : Nat → R)
    (hl : (P ++ u :: v :: Q).length = n) :
    det K n (P ++ u :: v :: Q) = K.neg (det K n (P ++ v :: u :: Q)) := by
  have L1 : ∀ a b c d : Nat → R, (P ++ a :: b :: Q).length = (P ++ c :: d :: Q).length := fun a b c d => by
    rw [len_app', len_app']
    rfl
  have L2 : ∀ a b : Nat → R, (P ++ a :: b :: Q) = (P ++ [a]) ++ b :: Q := fun a b => (app_assoc' P [a] _).symm
  have h0 := det_adj K n P Q (clin K K.one u K.one v) ((L1 _ _ _ _).trans hl)
  have e1 := det_lin K n P (clin K K.one u K.one v :: Q) u v K.one K.one ((L1 _ _ _ _).trans hl)
  have eu := det_lin K n (P ++ [u]) Q u v K.one K.one (by rw [← L2]; exact (L1 _ _ _ _).trans hl)
  have ev := det_lin K n (P ++ [v]) Q u v K.one K.one (by rw [← L2]; exact (L1 _ _ _ _).trans hl)
  rw [← L2, ← L2, ← L2] at eu
  rw [← L2, ← L2, ← L2] at ev
  have zu := det_adj K n P Q u ((L1 _ _ _ _).trans hl)
  have zv := det_adj K n P Q v ((L1 _ _ _ _).trans hl)
  rw [eu, ev, zu, zv, swap_alg, h0] at e1
  exact neg_unique K _ _ e1.symm

/-- **Two equal columns anywhere give determinant 0.** -/
theorem det_eq_cols (n : Nat) (Q : List (Nat → R)) (u : Nat → R) :
    ∀ (M P : List (Nat → R)), (P ++ u :: (M ++ u :: Q)).length = n → det K n (P ++ u :: (M ++ u :: Q)) = K.zero
  | [], P, hl => det_adj K n P Q u hl
  | m :: M, P, hl => by
    have hs := det_swap K n P (M ++ u :: Q) u m hl
    have e : P ++ m :: u :: (M ++ u :: Q) = (P ++ [m]) ++ u :: (M ++ u :: Q) := (app_assoc' P [m] _).symm
    have hl' : ((P ++ [m]) ++ u :: (M ++ u :: Q)).length = n := by
      rw [← e, len_app']
      rw [len_app'] at hl
      exact hl
    show det K n (P ++ u :: m :: (M ++ u :: Q)) = K.zero
    rw [hs, e, det_eq_cols n Q u M (P ++ [m]) hl', neg_zero']

/-! ## Combinations of columns and the kernel -/

/-- `Σ_k x_k c_k`, as a column. -/
def comb : List (R × (Nat → R)) → Nat → R
  | [] => fun _ => K.zero
  | (x, c) :: rest => clin K x c K.one (comb rest)

/-- `Σ_k x_k det(P, c_k, Q)`. -/
def sumC (n : Nat) (P Q : List (Nat → R)) : List (R × (Nat → R)) → R
  | [] => K.zero
  | (x, c) :: rest => K.add (K.mul x (det K n (P ++ c :: Q))) (sumC n P Q rest)

/-- **det(P, Σ_k x_k c_k, Q) = Σ_k x_k det(P, c_k, Q).** -/
theorem det_comb (n : Nat) (P Q : List (Nat → R)) (w0 : Nat → R) (hl : (P ++ w0 :: Q).length = n) :
    ∀ ps, det K n (P ++ comb K ps :: Q) = sumC K n P Q ps
  | [] => det_zero_col K n P Q _ ((len_col P Q _ w0).trans hl) (fun _ _ => rfl)
  | (x, c) :: rest => by
    show det K n (P ++ clin K x c K.one (comb K rest) :: Q) = K.add (K.mul x (det K n (P ++ c :: Q))) (sumC K n P Q rest)
    rw [det_lin K n P Q c (comb K rest) x K.one ((len_col P Q _ w0).trans hl), K.one_mul,
      det_comb n P Q w0 hl rest]

def zipL : List R → List (Nat → R) → List (R × (Nat → R))
  | [], _ => []
  | _ :: _, [] => []
  | x :: xs, c :: cs => (x, c) :: zipL xs cs

theorem sumC_app (n : Nat) (P Q : List (Nat → R)) :
    ∀ a b, sumC K n P Q (a ++ b) = K.add (sumC K n P Q a) (sumC K n P Q b)
  | [], b => (K.zero_add _).symm
  | (x, c) :: a, b => by
    show K.add (K.mul x (det K n (P ++ c :: Q))) (sumC K n P Q (a ++ b))
      = K.add (K.add (K.mul x (det K n (P ++ c :: Q))) (sumC K n P Q a)) (sumC K n P Q b)
    rw [sumC_app n P Q a b, K.add_assoc]

/-- Terms whose column already stands in `P` contribute 0. -/
theorem sum_in_P (n : Nat) (Q : List (Nat → R)) (c0 : Nat → R) :
    ∀ (P2 P1 : List (Nat → R)) (xs : List R), ((P1 ++ P2) ++ c0 :: Q).length = n →
      sumC K n (P1 ++ P2) Q (zipL xs P2) = K.zero
  | [], _, [], _ => rfl
  | [], _, _ :: _, _ => rfl
  | _ :: _, _, [], _ => rfl
  | c :: P2, P1, x :: xs, hl => by
    have e : (P1 ++ [c]) ++ P2 = P1 ++ c :: P2 := app_assoc' P1 [c] P2
    have hl' : (((P1 ++ [c]) ++ P2) ++ c0 :: Q).length = n := by rw [e]; exact hl
    have hz : det K n ((P1 ++ c :: P2) ++ c :: Q) = K.zero := by
      rw [app_assoc']
      apply det_eq_cols K n Q c P2 P1
      have h2 : ((P1 ++ c :: P2) ++ c :: Q).length = n := (len_col _ Q c c0).trans hl
      rw [app_assoc'] at h2
      exact h2
    show K.add (K.mul x (det K n ((P1 ++ c :: P2) ++ c :: Q))) (sumC K n (P1 ++ c :: P2) Q (zipL xs P2)) = K.zero
    rw [hz, mul_zero, ← e, sum_in_P n Q c0 P2 (P1 ++ [c]) xs hl', K.zero_add]

/-- Terms whose column already stands in `Q` contribute 0. -/
theorem sum_in_Q (n : Nat) (P : List (Nat → R)) (c0 : Nat → R) :
    ∀ (Q2 Q1 : List (Nat → R)) (xs : List R), (P ++ c0 :: (Q1 ++ Q2)).length = n →
      sumC K n P (Q1 ++ Q2) (zipL xs Q2) = K.zero
  | [], _, [], _ => rfl
  | [], _, _ :: _, _ => rfl
  | _ :: _, _, [], _ => rfl
  | c :: Q2, Q1, x :: xs, hl => by
    have e : (Q1 ++ [c]) ++ Q2 = Q1 ++ c :: Q2 := app_assoc' Q1 [c] Q2
    have hl' : (P ++ c0 :: ((Q1 ++ [c]) ++ Q2)).length = n := by rw [e]; exact hl
    have hz : det K n (P ++ c :: (Q1 ++ c :: Q2)) = K.zero :=
      det_eq_cols K n Q2 c Q1 P ((len_col P _ c c0).trans hl)
    show K.add (K.mul x (det K n (P ++ c :: (Q1 ++ c :: Q2)))) (sumC K n P (Q1 ++ c :: Q2) (zipL xs Q2)) = K.zero
    rw [hz, mul_zero, ← e, sum_in_Q n P c0 Q2 (Q1 ++ [c]) xs hl', K.zero_add]

/-- **det A ≠ 0 and A x = 0 force x = 0**, for every size `n`, over a
    commutative ring without zero divisors. The matrix is `A = (P, c, Q)`, the
    coefficient of the column `c` is `x`, and `A x = 0` means that the column
    `Σ_k x_k c_k` vanishes on the `n` rows. Since `c` can be any column, every
    coefficient is 0. -/
theorem kernel_trivial (hK : NoZD K) (n : Nat) (P Q : List (Nat → R)) (c : Nat → R) (xP xQ : List R) (x : R)
    (hl : (P ++ c :: Q).length = n) (hdet : det K n (P ++ c :: Q) ≠ K.zero)
    (hAx : ∀ r, r < n → comb K (zipL xP P ++ (x, c) :: zipL xQ Q) r = K.zero) : x = K.zero := by
  have h0 := det_zero_col K n P Q _ ((len_col P Q _ c).trans hl) hAx
  rw [det_comb K n P Q c hl, sumC_app] at h0
  have hP : sumC K n P Q (zipL xP P) = K.zero := sum_in_P K n Q c P [] xP hl
  have hQ : sumC K n P Q (zipL xQ Q) = K.zero := sum_in_Q K n P c Q [] xQ hl
  rw [hP] at h0
  have h1 : K.add K.zero (K.add (K.mul x (det K n (P ++ c :: Q))) (sumC K n P Q (zipL xQ Q))) = K.zero := h0
  rw [hQ, K.zero_add, add_zero'] at h1
  cases hK x _ h1 with
  | inl hx => exact hx
  | inr hd => exact absurd hd hdet

end Det
end DetN

#print axioms DetN.app_nil'
#print axioms DetN.app_assoc'
#print axioms DetN.map_app'
#print axioms DetN.len_app'
#print axioms DetN.len_map'
#print axioms DetN.neg_zero'
#print axioms DetN.neg_add'
#print axioms DetN.mul_neg'
#print axioms DetN.sgn_zero
#print axioms DetN.sgn_add
#print axioms DetN.sgn_mul
#print axioms DetN.det_succ
#print axioms DetN.lapS_split
#print axioms DetN.len_fix
#print axioms DetN.lapS_vanish
#print axioms DetN.reshape2
#print axioms DetN.det_adj
#print axioms DetN.len_step
#print axioms DetN.len_col
#print axioms DetN.lin_comb
#print axioms DetN.lin_zero
#print axioms DetN.swap_mul
#print axioms DetN.term_lin
#print axioms DetN.term_col
#print axioms DetN.lapS_lin_suf
#print axioms DetN.lapS_lin_pre
#print axioms DetN.det_lin
#print axioms DetN.peq_refl
#print axioms DetN.peq_app
#print axioms DetN.peq_map
#print axioms DetN.peq_len
#print axioms DetN.lapS_congr
#print axioms DetN.det_congr
#print axioms DetN.det_zero_col
#print axioms DetN.swap_alg
#print axioms DetN.det_swap
#print axioms DetN.det_eq_cols
#print axioms DetN.det_comb
#print axioms DetN.sumC_app
#print axioms DetN.sum_in_P
#print axioms DetN.sum_in_Q
#print axioms DetN.kernel_trivial
