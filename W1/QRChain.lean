/-
  QRChain.lean
  Quadratic reciprocity for all distinct odd primes p, q (links 42-46).

  Lean 4 core plus FTAChain and FrobChain. Proofs are hand-written terms
  and plain rewriting; no omega / simp / ring / decide / norm_num /
  linarith. Divisibility and congruence are FTAChain's `Dv` and `rem`.

  An odd prime is written `h + h + 1`, so that (p-1)/2 is `h`.
  Signs are Booleans: `qr p a = true` means "a is a square mod p",
  and the sign (-1)^n is read from the parity `par n`.

  Proved here:
    roots_le        a polynomial over F_p with leading coefficient
                    not ≡ 0 has at most (degree) distinct roots
    euler_pm        p ∤ a → a^h ≡ 1 or a^h ≡ p-1
    euler_iff       p ∤ a → (a^h ≡ 1 ↔ a is a square mod p)
    gauss_lemma     p ∤ a → (a is a square ↔ μ is even)
    eisenstein_par  a odd, p ∤ a → μ ≡ Σ_{k=1}^{h} ⌊k a / p⌋ (mod 2)
    lattice         Σ_{k=1}^{h} ⌊k q/p⌋ + Σ_{k=1}^{g} ⌊k p/q⌋ = h g
    qr_law          (p|q)(q|p) = (-1)^(h g)
-/
import W1.FrobChain

namespace QRChain
open FTAChain FrobChain

/-! ## Order and cancellation -/

theorem add_left_cancel' : ∀ (a b c : Nat), a + b = a + c → b = c
  | 0, b, c, h => by rw [nzero_add, nzero_add] at h; exact h
  | a + 1, b, c, h => by
    rw [Nat.add_right_comm a 1 b, Nat.add_right_comm a 1 c] at h
    exact add_left_cancel' a b c (succ_inj' h)

theorem add_right_cancel' (a b c : Nat) (h : b + a = c + a) : b = c := by
  rw [Nat.add_comm b a, Nat.add_comm c a] at h
  exact add_left_cancel' a b c h

theorem le_of_add_le_add_left' (a b c : Nat) (h : a + b ≤ a + c) : b ≤ c :=
  match Nat.le.dest h with
  | ⟨k, hk⟩ => Nat.le.intro (add_left_cancel' a _ _ (by rw [← Nat.add_assoc]; exact hk))

theorem lt_of_add_lt_add_left' (a b c : Nat) (h : a + b < a + c) : b < c :=
  le_of_add_le_add_left' a (b + 1) c h

theorem add_sub_of_le' : ∀ (a b : Nat), a ≤ b → a + (b - a) = b
  | 0, b, _ => by rw [nzero_add]; rfl
  | a + 1, 0, h => absurd h (Nat.not_succ_le_zero a)
  | a + 1, b + 1, h => by
    rw [Nat.succ_sub_succ, Nat.add_right_comm]
    exact congrArg Nat.succ (add_sub_of_le' a b (Nat.le_of_succ_le_succ h))

theorem lt_irrefl_of_le (a b : Nat) (h1 : a < b) (h2 : b ≤ a) : False :=
  Nat.lt_irrefl a (Nat.lt_of_lt_of_le h1 h2)

theorem eq_zero_of_add_eq_self (a b : Nat) (h : a + b = a) : b = 0 :=
  add_left_cancel' a b 0 h

theorem lt_of_le_of_ne' (a b : Nat) (h1 : a ≤ b) (h2 : a ≠ b) : a < b :=
  match Nat.eq_or_lt_of_le h1 with
  | Or.inl e => absurd e h2
  | Or.inr l => l

/-! ## Parity -/

def par : Nat → Bool
  | 0 => false
  | n + 1 => !par n

def bx : Bool → Bool → Bool
  | true, b => !b
  | false, b => b

theorem par_add (a : Nat) : ∀ b : Nat, par (a + b) = bx (par a) (par b)
  | 0 => by cases par a <;> rfl
  | b + 1 => by
    show (!par (a + b)) = bx (par a) (!par b)
    rw [par_add a b]
    cases par a <;> cases par b <;> rfl

theorem par_mul (a : Nat) : ∀ b : Nat, par (a * b) = (par a && par b)
  | 0 => by show false = (par a && false); cases par a <;> rfl
  | b + 1 => by
    show par (a * b + a) = (par a && !par b)
    rw [par_add, par_mul a b]
    cases par a <;> cases par b <;> rfl

theorem par_double (a : Nat) : par (a + a) = false := by
  rw [par_add]; cases par a <;> rfl

theorem par_split : ∀ n : Nat,
    (par n = false → ∃ k, n = k + k) ∧ (par n = true → ∃ k, n = k + k + 1)
  | 0 => ⟨fun _ => ⟨0, rfl⟩, fun h => Bool.noConfusion h⟩
  | n + 1 => by
    have ih := par_split n
    constructor
    · intro h
      have h' : par n = true := by
        revert h; show (!par n) = false → par n = true
        cases par n <;> intro h <;> first | rfl | exact Bool.noConfusion h
      match ih.2 h' with
      | ⟨k, hk⟩ => exact ⟨k + 1, by rw [hk, ← Nat.add_assoc, Nat.add_right_comm k 1 k]⟩
    · intro h
      have h' : par n = false := by
        revert h; show (!par n) = true → par n = false
        cases par n <;> intro h <;> first | rfl | exact Bool.noConfusion h
      match ih.1 h' with
      | ⟨k, hk⟩ => exact ⟨k, by rw [hk]⟩

theorem bx_self (a : Bool) : bx a a = false := by cases a <;> rfl
theorem bx_false (a : Bool) : bx a false = a := by cases a <;> rfl
theorem bx_comm (a b : Bool) : bx a b = bx b a := by cases a <;> cases b <;> rfl
theorem bx_assoc (a b c : Bool) : bx (bx a b) c = bx a (bx b c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-! ## Finite sums and products over 1..n -/

def sum1 : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sum1 n f + f (n + 1)

def prod1 : Nat → (Nat → Nat) → Nat
  | 0, _ => 1
  | n + 1, f => prod1 n f * f (n + 1)

theorem sum1_ext : ∀ (n : Nat) (f g : Nat → Nat), (∀ k, 0 < k → k ≤ n → f k = g k) →
    sum1 n f = sum1 n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    show sum1 n f + f (n + 1) = sum1 n g + g (n + 1)
    rw [sum1_ext n f g (fun k h0 hk => h k h0 (Nat.le_succ_of_le hk)),
      h (n + 1) (Nat.zero_lt_succ n) (Nat.le_refl _)]

theorem prod1_ext : ∀ (n : Nat) (f g : Nat → Nat), (∀ k, 0 < k → k ≤ n → f k = g k) →
    prod1 n f = prod1 n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    show prod1 n f * f (n + 1) = prod1 n g * g (n + 1)
    rw [prod1_ext n f g (fun k h0 hk => h k h0 (Nat.le_succ_of_le hk)),
      h (n + 1) (Nat.zero_lt_succ n) (Nat.le_refl _)]

theorem sum1_add : ∀ (n : Nat) (f g : Nat → Nat),
    sum1 n (fun k => f k + g k) = sum1 n f + sum1 n g
  | 0, _, _ => rfl
  | n + 1, f, g => by
    show sum1 n (fun k => f k + g k) + (f (n + 1) + g (n + 1))
      = (sum1 n f + f (n + 1)) + (sum1 n g + g (n + 1))
    rw [sum1_add n f g]
    exact mid4 _ _ _ _

theorem sum1_mul_left : ∀ (n : Nat) (f : Nat → Nat) (c : Nat),
    c * sum1 n f = sum1 n (fun k => c * f k)
  | 0, _, _ => rfl
  | n + 1, f, c => by
    show c * (sum1 n f + f (n + 1)) = sum1 n (fun k => c * f k) + c * f (n + 1)
    rw [nleft_distrib, sum1_mul_left n f c]

theorem sum1_const : ∀ (n c : Nat), sum1 n (fun _ => c) = n * c
  | 0, c => (nzero_mul c).symm
  | n + 1, c => by
    show sum1 n (fun _ => c) + c = (n + 1) * c
    rw [sum1_const n c, nsucc_mul]

theorem sum1_swap (f : Nat → Nat → Nat) (B : Nat) : ∀ A : Nat,
    sum1 A (fun x => sum1 B (fun y => f x y)) = sum1 B (fun y => sum1 A (fun x => f x y))
  | 0 => by
    show 0 = sum1 B (fun _ => 0)
    rw [sum1_const, Nat.mul_zero]
  | A + 1 => by
    show sum1 A (fun x => sum1 B (fun y => f x y)) + sum1 B (fun y => f (A + 1) y)
      = sum1 B (fun y => sum1 A (fun x => f x y) + f (A + 1) y)
    rw [sum1_swap f B A, sum1_add]

theorem prod1_mul : ∀ (n : Nat) (f g : Nat → Nat),
    prod1 n (fun k => f k * g k) = prod1 n f * prod1 n g
  | 0, _, _ => rfl
  | n + 1, f, g => by
    show prod1 n (fun k => f k * g k) * (f (n + 1) * g (n + 1))
      = (prod1 n f * f (n + 1)) * (prod1 n g * g (n + 1))
    rw [prod1_mul n f g]
    exact mmid4 _ _ _ _

theorem pow_add' (a m : Nat) : ∀ n : Nat, a ^ (m + n) = a ^ m * a ^ n
  | 0 => (Nat.mul_one _).symm
  | n + 1 => by
    show a ^ (m + n) * a = a ^ m * (a ^ n * a)
    rw [pow_add' a m n, nmul_assoc]

theorem pow_mul' (a m : Nat) : ∀ n : Nat, a ^ (m * n) = (a ^ m) ^ n
  | 0 => rfl
  | n + 1 => by
    show a ^ (m * n + m) = (a ^ m) ^ n * a ^ m
    rw [pow_add', pow_mul' a m n]

theorem prod1_const : ∀ (n c : Nat), prod1 n (fun _ => c) = c ^ n
  | 0, _ => rfl
  | n + 1, c => by
    show prod1 n (fun _ => c) * c = c ^ n * c
    rw [prod1_const n c]

theorem prod1_pow (c : Nat) : ∀ (n : Nat) (e : Nat → Nat),
    prod1 n (fun k => c ^ e k) = c ^ sum1 n e
  | 0, _ => rfl
  | n + 1, e => by
    show prod1 n (fun k => c ^ e k) * c ^ e (n + 1) = c ^ (sum1 n e + e (n + 1))
    rw [prod1_pow c n e, pow_add']

/-! ## Congruence modulo m' + 1 -/

theorem rem_of_lt (m' x : Nat) (h : x < m' + 1) : rem (m' + 1) x = x :=
  match Nat.le.dest h with
  | ⟨k, hk⟩ => by
    have hk' : x + (k + 1) = m' + 1 := by rw [Nat.add_comm k 1, ← Nat.add_assoc]; exact hk
    have e := rem_div m' 0 x k hk'
    rw [nzero_mul, nzero_add] at e
    exact e

theorem rem_lt' (m' n : Nat) : rem (m' + 1) n < m' + 1 :=
  match rem_lt m' n with
  | ⟨k, hk⟩ => by
    show rem (m' + 1) n + 1 ≤ m' + 1
    exact Nat.le.intro (by rw [Nat.add_assoc, Nat.add_comm 1 k]; exact hk)

theorem rem_zero_of_dv (m' n : Nat) (h : Dv (m' + 1) n) : rem (m' + 1) n = 0 :=
  match h with
  | ⟨q, hq⟩ => by
    rw [hq]
    exact rem_div m' q 0 m' (nzero_add (m' + 1))

theorem dv_of_rem_zero (m' n : Nat) (h : rem (m' + 1) n = 0) : Dv (m' + 1) n :=
  match rem_spec m' n with
  | ⟨q, r, _, hn, _, hr⟩ => by
    have r0 : r = 0 := hr.symm.trans h
    exact ⟨q, by rw [hn, r0]; rfl⟩

theorem rem_mul_left (m' a c : Nat) :
    rem (m' + 1) (a * c) = rem (m' + 1) (rem (m' + 1) a * c) :=
  match rem_spec m' a with
  | ⟨q, r, _, ha, _, hr⟩ => by
    rw [hr, ha, nright_distrib, nmul_assoc q (m' + 1) c, nmul_comm (m' + 1) c,
      ← nmul_assoc q c (m' + 1), rem_add_mul]

theorem rem_mul_congr (m' a b c : Nat) (h : rem (m' + 1) a = rem (m' + 1) b) :
    rem (m' + 1) (a * c) = rem (m' + 1) (b * c) := by
  rw [rem_mul_left m' a c, h, ← rem_mul_left m' b c]

theorem rem_mul_congr' (m' a b c : Nat) (h : rem (m' + 1) a = rem (m' + 1) b) :
    rem (m' + 1) (c * a) = rem (m' + 1) (c * b) := by
  rw [nmul_comm c a, nmul_comm c b]; exact rem_mul_congr m' a b c h

theorem rem_mul_congr2 (m' a b c d : Nat) (h1 : rem (m' + 1) a = rem (m' + 1) b)
    (h2 : rem (m' + 1) c = rem (m' + 1) d) : rem (m' + 1) (a * c) = rem (m' + 1) (b * d) :=
  Eq.trans (rem_mul_congr m' a b c h1) (rem_mul_congr' m' c d b h2)

theorem rem_add_congr' (m' a b c : Nat) (h : rem (m' + 1) a = rem (m' + 1) b) :
    rem (m' + 1) (c + a) = rem (m' + 1) (c + b) := by
  rw [Nat.add_comm c a, Nat.add_comm c b]; exact rem_add_congr m' a b c h

theorem rem_add_congr2 (m' a b c d : Nat) (h1 : rem (m' + 1) a = rem (m' + 1) b)
    (h2 : rem (m' + 1) c = rem (m' + 1) d) : rem (m' + 1) (a + c) = rem (m' + 1) (b + d) :=
  Eq.trans (rem_add_congr m' a b c h1) (rem_add_congr' m' c d b h2)

theorem rem_pow_congr (m' a b : Nat) (h : rem (m' + 1) a = rem (m' + 1) b) :
    ∀ n : Nat, rem (m' + 1) (a ^ n) = rem (m' + 1) (b ^ n)
  | 0 => rfl
  | n + 1 => rem_mul_congr2 m' _ _ _ _ (rem_pow_congr m' a b h n) h

theorem rem_cancel_add (m' a b c : Nat) (h : rem (m' + 1) (a + c) = rem (m' + 1) (b + c)) :
    rem (m' + 1) a = rem (m' + 1) b := by
  have h2 := rem_add_congr m' _ _ (m' * c) h
  have e : ∀ x, x + c + m' * c = c * (m' + 1) + x := fun x => by
    rw [Nat.add_assoc x c (m' * c), Nat.add_comm c (m' * c), ← nsucc_mul m' c,
      nmul_comm (m' + 1) c, Nat.add_comm x (c * (m' + 1))]
  rw [e a, e b, rem_add_mul, rem_add_mul] at h2
  exact h2

theorem dv_of_rem_add (m' u v : Nat) (h : rem (m' + 1) (u + v) = rem (m' + 1) u) :
    Dv (m' + 1) v := by
  apply dv_of_rem_zero
  have h2 : rem (m' + 1) (v + u) = rem (m' + 1) (0 + u) := by
    rw [Nat.add_comm v u, nzero_add]; exact h
  exact rem_cancel_add m' v 0 u h2

theorem rem_add_dv (m' u v : Nat) (h : Dv (m' + 1) v) : rem (m' + 1) (u + v) = rem (m' + 1) u :=
  match h with
  | ⟨q, hq⟩ => by rw [hq, Nat.add_comm u, rem_add_mul]

theorem rem_prod1_congr (m' : Nat) (f g : Nat → Nat) : ∀ n : Nat,
    (∀ k, 0 < k → k ≤ n → rem (m' + 1) (f k) = rem (m' + 1) (g k)) →
    rem (m' + 1) (prod1 n f) = rem (m' + 1) (prod1 n g)
  | 0, _ => rfl
  | n + 1, h =>
    rem_mul_congr2 m' _ _ _ _
      (rem_prod1_congr m' f g n (fun k h0 hk => h k h0 (Nat.le_succ_of_le hk)))
      (h (n + 1) (Nat.zero_lt_succ n) (Nat.le_refl _))

/-! ## Primes -/

theorem euclid (p a b : Nat) (hp : Pr p) (h : Dv p (a * b)) : Dv p a ∨ Dv p b :=
  match hp, a, h with
  | _, 0, _ => Or.inl ⟨0, (nzero_mul p).symm⟩
  | ⟨⟨j, hj⟩, hpr⟩, a + 1, h => by
    subst hj; exact euclid_core j a b hpr h

theorem eq_zero_of_dv_lt (d t : Nat) (h : Dv d t) (hl : t < d) : t = 0 :=
  match h with
  | ⟨0, hq⟩ => by rw [hq, nzero_mul]
  | ⟨q + 1, hq⟩ => by
    rw [hq, nsucc_mul] at hl
    exact absurd (Nat.lt_of_le_of_lt (Nat.le_add_left d (q * d)) hl) (Nat.lt_irrefl d)

theorem not_dv_of_lt (d k : Nat) (h0 : 0 < k) (hk : k < d) (h : Dv d k) : False := by
  have e := eq_zero_of_dv_lt d k h hk
  rw [e] at h0
  exact Nat.lt_irrefl 0 h0

theorem not_dv_prod1 (p : Nat) (hp : Pr p) (f : Nat → Nat) : ∀ n : Nat,
    (∀ k, 0 < k → k ≤ n → ¬ Dv p (f k)) → ¬ Dv p (prod1 n f)
  | 0, _, hd =>
    match hp with
    | ⟨⟨j, hj⟩, _⟩ => by subst hj; exact dv_one_absurd j hd
  | n + 1, h, hd =>
    match euclid p _ _ hp hd with
    | Or.inl h1 => not_dv_prod1 p hp f n (fun k h0 hk => h k h0 (Nat.le_succ_of_le hk)) h1
    | Or.inr h2 => h (n + 1) (Nat.zero_lt_succ n) (Nat.le_refl _) h2

theorem cancel_core (m' a u v : Nat) (hp : Pr (m' + 1)) (ha : ¬ Dv (m' + 1) a)
    (hv : v < m' + 1) (huv : u ≤ v)
    (h : rem (m' + 1) (a * u) = rem (m' + 1) (a * v)) : u = v :=
  match Nat.le.dest huv with
  | ⟨t, ht⟩ => by
    rw [← ht, nleft_distrib] at h
    have hd := dv_of_rem_add m' _ _ h.symm
    match euclid _ _ _ hp hd with
    | Or.inl hda => exact absurd hda ha
    | Or.inr hdt =>
      have htv : t ≤ v := Nat.le.intro (by rw [Nat.add_comm]; exact ht)
      have ht0 : t = 0 := eq_zero_of_dv_lt _ _ hdt (Nat.lt_of_le_of_lt htv hv)
      rw [← ht, ht0]; rfl

theorem rem_cancel_mul (m' a x y : Nat) (hp : Pr (m' + 1)) (ha : ¬ Dv (m' + 1) a)
    (h : rem (m' + 1) (a * x) = rem (m' + 1) (a * y)) : rem (m' + 1) x = rem (m' + 1) y := by
  have hx := rem_mul_congr' m' x (rem (m' + 1) x) a (rem_idem m' x).symm
  have hy := rem_mul_congr' m' y (rem (m' + 1) y) a (rem_idem m' y).symm
  have e1 := (hx.symm.trans h).trans hy
  match Nat.le_total (rem (m' + 1) x) (rem (m' + 1) y) with
  | Or.inl hl => exact cancel_core m' a _ _ hp ha (rem_lt' m' y) hl e1
  | Or.inr hl => exact (cancel_core m' a _ _ hp ha (rem_lt' m' x) hl e1.symm).symm

/-! ## Lists -/

def memL (v : Nat) : List Nat → Prop
  | [] => False
  | x :: xs => v = x ∨ memL v xs

def nodupL : List Nat → Prop
  | [] => True
  | x :: xs => ¬ memL x xs ∧ nodupL xs

def allL (P : Nat → Prop) : List Nat → Prop
  | [] => True
  | x :: xs => P x ∧ allL P xs

theorem allL_mono (P Q : Nat → Prop) (r : Nat) (hPQ : ∀ x, P x → x ≠ r → Q x) :
    ∀ L : List Nat, allL P L → ¬ memL r L → allL Q L
  | [], _, _ => True.intro
  | x :: xs, ⟨hx, hxs⟩, hm =>
    ⟨hPQ x hx (fun e => hm (Or.inl e.symm)),
      allL_mono P Q r hPQ xs hxs (fun h => hm (Or.inr h))⟩

/-! ## Polynomials over F_p have at most (degree) roots -/

/-- Evaluation of a coefficient list, leading coefficient first. -/
def ev (x : Nat) : List Nat → Nat
  | [] => 0
  | c :: cs => c * x ^ cs.length + ev x cs

/-- Synthetic division by `X - r`: the quotient's coefficients. -/
def qd (r : Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | b, c :: cs => b :: qd r (b * r + c) cs

theorem qd_length (r : Nat) : ∀ (b : Nat) (cs : List Nat), (qd r b cs).length = cs.length
  | _, [] => rfl
  | _, _ :: cs => congrArg Nat.succ (qd_length r _ cs)

/-- The remainder theorem, without subtraction:
    `P(x) + r Q(x) = x Q(x) + P(r)`. -/
theorem qd_spec (x r : Nat) : ∀ (b : Nat) (cs : List Nat),
    ev x (b :: cs) + r * ev x (qd r b cs) = x * ev x (qd r b cs) + ev r (b :: cs)
  | b, [] => (nzero_add (b * 1)).symm
  | b, c :: cs => by
    have ih := qd_spec x r (b * r + c) cs
    have t1 : r * (b * x ^ cs.length) = b * r * x ^ cs.length := by
      rw [← nmul_assoc r b, nmul_comm r b]
    have t2 : x * (b * x ^ cs.length) = b * x ^ (cs.length + 1) := by
      rw [nmul_comm x, nmul_assoc]; rfl
    have t3 : b * r ^ (cs.length + 1) = b * r * r ^ cs.length := by
      rw [nmul_assoc]; show b * (r ^ cs.length * r) = _; rw [nmul_comm (r ^ cs.length) r]
    show b * x ^ (cs.length + 1) + (c * x ^ cs.length + ev x cs)
        + r * (b * x ^ (qd r (b * r + c) cs).length + ev x (qd r (b * r + c) cs))
      = x * (b * x ^ (qd r (b * r + c) cs).length + ev x (qd r (b * r + c) cs))
        + (b * r ^ (cs.length + 1) + (c * r ^ cs.length + ev r cs))
    rw [qd_length, nleft_distrib, nleft_distrib, t1, t2, t3]
    rw [Nat.add_assoc, Nat.add_assoc (b * x ^ (cs.length + 1))]
    apply congrArg (fun t => b * x ^ (cs.length + 1) + t)
    have hR : b * r * r ^ cs.length + (c * r ^ cs.length + ev r cs)
        = (b * r + c) * r ^ cs.length + ev r cs := by
      rw [← Nat.add_assoc, ← nright_distrib]
    have hL : (c * x ^ cs.length + ev x cs) + (b * r * x ^ cs.length + r * ev x (qd r (b * r + c) cs))
        = (b * r + c) * x ^ cs.length + ev x cs + r * ev x (qd r (b * r + c) cs) := by
      rw [nright_distrib, ← Nat.add_assoc (c * x ^ cs.length + ev x cs),
        Nat.add_right_comm (c * x ^ cs.length) (ev x cs), Nat.add_comm (c * x ^ cs.length)]
    rw [hR, hL]
    exact ih

/-- A root of `P` other than `r` is a root of the quotient by `X - r`. -/
theorem root_quot (m' : Nat) (hp : Pr (m' + 1)) (r s b : Nat) (cs : List Nat)
    (hr : r < m' + 1) (hs : s < m' + 1) (hrs : s ≠ r)
    (hPr : rem (m' + 1) (ev r (b :: cs)) = 0) (hPs : rem (m' + 1) (ev s (b :: cs)) = 0) :
    rem (m' + 1) (ev s (qd r b cs)) = 0 := by
  have hq := qd_spec s r b cs
  have h1 : rem (m' + 1) (0 + r * ev s (qd r b cs)) = rem (m' + 1) (0 + s * ev s (qd r b cs)) := by
    have a1 : rem (m' + 1) (ev s (b :: cs) + r * ev s (qd r b cs))
        = rem (m' + 1) (0 + r * ev s (qd r b cs)) := rem_add_congr m' _ 0 _ hPs
    have a2 : rem (m' + 1) (s * ev s (qd r b cs) + ev r (b :: cs))
        = rem (m' + 1) (s * ev s (qd r b cs) + 0) := rem_add_congr' m' _ 0 _ hPr
    rw [← a1, hq, a2, nzero_add]; rfl
  rw [nzero_add, nzero_add, nmul_comm r, nmul_comm s] at h1
  match dv_dec m' (ev s (qd r b cs)) with
  | Or.inl hd => exact rem_zero_of_dv m' _ hd
  | Or.inr hnd =>
    have e := rem_cancel_mul m' _ r s hp hnd h1
    rw [rem_of_lt m' r hr, rem_of_lt m' s hs] at e
    exact absurd e.symm hrs

theorem roots_le_n (m' : Nat) (hp : Pr (m' + 1)) : ∀ (n : Nat) (cs : List Nat) (c : Nat)
    (R : List Nat), cs.length = n → ¬ Dv (m' + 1) c → nodupL R →
    allL (fun x => x < m' + 1 ∧ rem (m' + 1) (ev x (c :: cs)) = 0) R →
    R.length ≤ n
  | n, _, _, [], _, _, _, _ => Nat.zero_le n
  | 0, [], c, x :: _, _, hc, _, ⟨⟨_, hx⟩, _⟩ => by
    have e : rem (m' + 1) c = 0 := by
      have hx' : rem (m' + 1) (c * 1 + 0) = 0 := hx
      rw [Nat.mul_one] at hx'; exact hx'
    exact absurd (dv_of_rem_zero m' c e) hc
  | 0, _ :: _, _, _ :: _, hl, _, _, _ => Nat.noConfusion hl
  | n + 1, [], _, _ :: _, hl, _, _, _ => Nat.noConfusion hl
  | n + 1, d :: ds, c, r :: R', hl, hc, ⟨hnm, hnd⟩, ⟨⟨hr, hPr⟩, hall⟩ => by
    have hds : (qd r (c * r + d) ds).length = n := by
      rw [qd_length]; exact succ_inj' hl
    have hall' : allL (fun x => x < m' + 1 ∧
        rem (m' + 1) (ev x (c :: qd r (c * r + d) ds)) = 0) R' :=
      allL_mono _ _ r
        (fun x ⟨hx, hPx⟩ hxr => ⟨hx, root_quot m' hp r x c (d :: ds) hr hx hxr hPr hPx⟩)
        R' hall hnm
    exact Nat.succ_le_succ (roots_le_n m' hp n _ c R' hds hc hnd hall')

/-- **Roots.** A polynomial over F_p whose leading coefficient is not `≡ 0`
    has at most (degree) distinct roots in `0..p-1`. -/
theorem roots_le (m' : Nat) (hp : Pr (m' + 1)) (c : Nat) (cs R : List Nat)
    (hc : ¬ Dv (m' + 1) c) (hR : nodupL R)
    (hroots : allL (fun x => x < m' + 1 ∧ rem (m' + 1) (ev x (c :: cs)) = 0) R) :
    R.length ≤ cs.length :=
  roots_le_n m' hp cs.length cs c R rfl hc hR hroots

/-! ## Euler's criterion.  Here p = h + h + 1. -/

theorem h_pos (h : Nat) (hp : Pr (h + h + 1)) : 0 < h :=
  match h, hp with
  | 0, ⟨⟨j, hj⟩, _⟩ => absurd (succ_inj' hj).symm (succ_ne_zero' j)
  | h + 1, _ => Nat.zero_lt_succ h

theorem rem_one (m' : Nat) (h0 : 0 < m') : rem (m' + 1) 1 = 1 :=
  rem_of_lt m' 1 (Nat.succ_le_succ h0)

theorem hh_pos (h : Nat) (hp : Pr (h + h + 1)) : 0 < h + h :=
  Nat.lt_of_lt_of_le (h_pos h hp) (Nat.le_add_right h h)

/-- Fermat in the form `y^(p-1) ≡ 1` for `p ∤ y`. -/
theorem fermat1 (h y : Nat) (hp : Pr (h + h + 1)) (hy : ¬ Dv (h + h + 1) y) :
    rem (h + h + 1) (y ^ (h + h)) = 1 := by
  have f := fermat (h + h + 1) hp y
  have f' : rem (h + h + 1) (y * y ^ (h + h)) = rem (h + h + 1) (y * 1) := by
    rw [nmul_comm, Nat.mul_one]; exact f
  rw [rem_cancel_mul (h + h) y _ 1 hp hy f']
  exact rem_one (h + h) (hh_pos h hp)

theorem sq_pow (x : Nat) : ∀ n : Nat, (x * x) ^ n = x ^ (n + n)
  | 0 => rfl
  | n + 1 => by
    show (x * x) ^ n * (x * x) = x ^ (n + 1 + (n + 1))
    rw [sq_pow x n, ← Nat.add_assoc (n + 1) n 1, Nat.add_right_comm n 1 n]
    exact (nmul_assoc _ x x).symm

/-- `x² ≡ 1` forces `x ≡ 1` or `x ≡ -1`. -/
theorem sq_one (m' : Nat) (hp : Pr (m' + 1)) (h0 : 0 < m') (x : Nat)
    (hx : rem (m' + 1) (x * x) = 1) : rem (m' + 1) x = 1 ∨ rem (m' + 1) x = m' := by
  have hrr : rem (m' + 1) (rem (m' + 1) x * rem (m' + 1) x) = 1 :=
    (rem_mul_congr2 m' _ _ _ _ (rem_idem m' x).symm (rem_idem m' x).symm).symm.trans hx
  have hlt := rem_lt' m' x
  revert hrr hlt
  cases rem (m' + 1) x with
  | zero =>
    intro hrr _
    have e0 : (0 : Nat) = 1 := hrr
    exact absurd e0 (fun e => Nat.noConfusion e)
  | succ t =>
    intro hrr hlt
    have e : (t + 1) * (t + 1) = t * (t + 1 + 1) + 1 := by rw [nsucc_mul]; rfl
    rw [e] at hrr
    have h2 : rem (m' + 1) (t * (t + 1 + 1) + 1) = rem (m' + 1) (0 + 1) := by
      rw [hrr, nzero_add]; exact (rem_one m' h0).symm
    have hd := dv_of_rem_zero m' _ (rem_cancel_add m' _ 0 1 h2)
    match euclid _ _ _ hp hd with
    | Or.inl ht =>
      have t0 : t = 0 := eq_zero_of_dv_lt _ _ ht (Nat.lt_trans (Nat.lt_succ_self t) hlt)
      rw [t0]; exact Or.inl rfl
    | Or.inr ht2 =>
      have hle : t + 1 + 1 ≤ m' + 1 := hlt
      match Nat.eq_or_lt_of_le hle with
      | Or.inl e2 => exact Or.inr (succ_inj' e2)
      | Or.inr l2 => exact absurd (eq_zero_of_dv_lt _ _ ht2 l2) (fun e => Nat.noConfusion e)

/-- **Euler, part 1.** For `p ∤ a`: `a^h ≡ 1` or `a^h ≡ p - 1`. -/
theorem euler_pm (h a : Nat) (hp : Pr (h + h + 1)) (ha : ¬ Dv (h + h + 1) a) :
    rem (h + h + 1) (a ^ h) = 1 ∨ rem (h + h + 1) (a ^ h) = (h + h + 1) - 1 := by
  have e : rem (h + h + 1) (a ^ h * a ^ h) = 1 := by
    rw [← pow_add']; exact fermat1 h a hp ha
  exact sq_one (h + h) hp (hh_pos h hp) _ e

/-- A square (of a unit) satisfies `a^h ≡ 1`. -/
theorem euler_of_sq (h a x : Nat) (hp : Pr (h + h + 1)) (ha : ¬ Dv (h + h + 1) a)
    (hx : rem (h + h + 1) (x * x) = rem (h + h + 1) a) : rem (h + h + 1) (a ^ h) = 1 := by
  have hnx : ¬ Dv (h + h + 1) x := fun hd =>
    ha (dv_of_rem_zero _ _ (hx.symm.trans (rem_zero_of_dv _ _ (dv_mul_right _ _ x hd))))
  rw [← rem_pow_congr (h + h) _ _ hx h, sq_pow]
  exact fermat1 h x hp hnx

def tailL : Nat → Nat → List Nat
  | 0, c => [c]
  | n + 1, c => 0 :: tailL n c

theorem tailL_length (c : Nat) : ∀ n : Nat, (tailL n c).length = n + 1
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (tailL_length c n)

theorem ev_tailL (x c : Nat) : ∀ n : Nat, ev x (tailL n c) = c
  | 0 => Nat.mul_one c
  | n + 1 => by
    show 0 * x ^ (tailL n c).length + ev x (tailL n c) = c
    rw [nzero_mul, nzero_add, ev_tailL x c n]

def sqL (m : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => rem m ((n + 1) * (n + 1)) :: sqL m n

theorem sqL_length (m : Nat) : ∀ n : Nat, (sqL m n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (sqL_length m n)

theorem sqL_mem (m v : Nat) : ∀ n : Nat, memL v (sqL m n) →
    ∃ y, 0 < y ∧ y ≤ n ∧ v = rem m (y * y)
  | 0, hm => False.elim hm
  | n + 1, Or.inl e => ⟨n + 1, Nat.zero_lt_succ n, Nat.le_refl _, e⟩
  | n + 1, Or.inr hm =>
    match sqL_mem m v n hm with
    | ⟨y, h0, hy, e⟩ => ⟨y, h0, Nat.le_succ_of_le hy, e⟩

theorem sq_expand (y t : Nat) : (y + t) * (y + t) = y * y + t * (y + (y + t)) := by
  rw [nleft_distrib (y + t) y t, nright_distrib y t y, nright_distrib y t t,
    nleft_distrib t y (y + t), nleft_distrib t y t, nmul_comm y t, Nat.add_assoc (y * y)]

theorem lt_p_of_le_h (h z : Nat) (hz : z ≤ h) : z < h + h + 1 :=
  Nat.lt_succ_of_le (Nat.le_trans hz (Nat.le_add_right h h))

/-- The squares of `1, ..., h` are distinct mod p. -/
theorem sq_distinct (h : Nat) (hp : Pr (h + h + 1)) (y z : Nat) (h0 : 0 < y) (hyz : y < z)
    (hz : z ≤ h) : rem (h + h + 1) (y * y) ≠ rem (h + h + 1) (z * z) := fun he =>
  match Nat.le.dest hyz with
  | ⟨k, hk⟩ => by
    have hz' : z = y + (k + 1) := hk.symm.trans (Nat.succ_add y k)
    rw [hz', sq_expand] at he
    have hd := dv_of_rem_add (h + h) _ _ he.symm
    match euclid _ _ _ hp hd with
    | Or.inl ht =>
      have hkz : k + 1 ≤ z := Nat.le.intro (by rw [Nat.add_comm, ← hz'])
      exact not_dv_of_lt _ (k + 1) (Nat.zero_lt_succ k)
        (lt_p_of_le_h h _ (Nat.le_trans hkz hz)) ht
    | Or.inr hs =>
      have hs' : y + (y + (k + 1)) ≤ h + h :=
        Nat.add_le_add (Nat.le_trans (Nat.le_of_lt hyz) hz) (by rw [← hz']; exact hz)
      exact not_dv_of_lt _ _ (Nat.lt_of_lt_of_le h0 (Nat.le_add_right y _))
        (Nat.lt_succ_of_le hs') hs

theorem sqL_nodup (h : Nat) (hp : Pr (h + h + 1)) : ∀ n : Nat, n ≤ h →
    nodupL (sqL (h + h + 1) n)
  | 0, _ => True.intro
  | n + 1, hn =>
    ⟨fun hm =>
      match sqL_mem _ _ n hm with
      | ⟨y, h0, hy, e⟩ =>
        sq_distinct h hp y (n + 1) h0 (Nat.lt_succ_of_le hy) hn e.symm,
      sqL_nodup h hp n (Nat.le_trans (Nat.le_succ n) hn)⟩

/-- `X^h - 1`, written `X^h + (p - 1)`; its roots are the `v` with `v^h ≡ 1`. -/
theorem root_of_pow (h' v : Nat) (hv : rem (h' + 1 + (h' + 1) + 1) (v ^ (h' + 1)) = 1) :
    rem (h' + 1 + (h' + 1) + 1) (ev v (1 :: tailL h' (h' + 1 + (h' + 1)))) = 0 := by
  show rem _ (1 * v ^ (tailL h' (h' + 1 + (h' + 1))).length + ev v (tailL h' _)) = 0
  rw [tailL_length, ev_tailL, Nat.one_mul]
  have e1 := rem_add_congr (h' + 1 + (h' + 1)) _ 1 (h' + 1 + (h' + 1))
    (hv.trans (rem_one _ (Nat.zero_lt_succ _)).symm)
  rw [e1, Nat.add_comm 1]
  exact rem_zero_of_dv _ _ (dv_refl _)

theorem sq_search (m a : Nat) : ∀ n : Nat,
    (∃ y, rem m (y * y) = rem m a) ∨ (∀ y, y ≤ n → rem m (y * y) ≠ rem m a)
  | 0 =>
    match Nat.decEq (rem m (0 * 0)) (rem m a) with
    | isTrue e => Or.inl ⟨0, e⟩
    | isFalse ne => Or.inr (fun y hy => by
        have y0 : y = 0 := Nat.le_antisymm hy (Nat.zero_le y)
        rw [y0]; exact ne)
  | n + 1 =>
    match sq_search m a n with
    | Or.inl ex => Or.inl ex
    | Or.inr hall =>
      match Nat.decEq (rem m ((n + 1) * (n + 1))) (rem m a) with
      | isTrue e => Or.inl ⟨n + 1, e⟩
      | isFalse ne => Or.inr (fun y hy =>
          match Nat.eq_or_lt_of_le hy with
          | Or.inl e => by rw [e]; exact ne
          | Or.inr l => hall y (Nat.le_of_lt_succ l))

/-- **Euler, part 2.** For `p ∤ a`: `a^h ≡ 1` exactly when `a` is a square mod p. -/
theorem euler_iff (h a : Nat) (hp : Pr (h + h + 1)) (ha : ¬ Dv (h + h + 1) a) :
    rem (h + h + 1) (a ^ h) = 1 ↔ ∃ x, rem (h + h + 1) (x * x) = rem (h + h + 1) a := by
  constructor
  · intro hah
    match sq_search (h + h + 1) a h with
    | Or.inl ex => exact ex
    | Or.inr hall =>
      exfalso
      match h, hp, ha, hah, hall with
      | 0, hp, _, _, _ => exact Nat.lt_irrefl 0 (h_pos 0 hp)
      | h' + 1, hp, ha, hah, hall =>
        have hnm : ¬ memL (rem (h' + 1 + (h' + 1) + 1) a) (sqL (h' + 1 + (h' + 1) + 1) (h' + 1)) :=
          fun hm =>
            match sqL_mem _ _ _ hm with
            | ⟨y, _, hy, e⟩ => hall y hy e.symm
        have hroots : allL (fun x => x < h' + 1 + (h' + 1) + 1 ∧
            rem (h' + 1 + (h' + 1) + 1) (ev x (1 :: tailL h' (h' + 1 + (h' + 1)))) = 0)
            (rem (h' + 1 + (h' + 1) + 1) a :: sqL (h' + 1 + (h' + 1) + 1) (h' + 1)) := by
          refine ⟨⟨rem_lt' _ a, root_of_pow h' _ ?_⟩, ?_⟩
          · rw [rem_pow_congr _ _ _ (rem_idem _ a)]; exact hah
          · have gen : ∀ n, n ≤ h' + 1 → allL (fun x => x < h' + 1 + (h' + 1) + 1 ∧
                rem (h' + 1 + (h' + 1) + 1) (ev x (1 :: tailL h' (h' + 1 + (h' + 1)))) = 0)
                (sqL (h' + 1 + (h' + 1) + 1) n) := by
              intro n
              induction n with
              | zero => intro _; exact True.intro
              | succ n ih =>
                intro hn
                refine ⟨⟨rem_lt' _ _, root_of_pow h' _ ?_⟩, ih (Nat.le_trans (Nat.le_succ n) hn)⟩
                rw [rem_pow_congr _ _ _ (rem_idem _ _), sq_pow]
                apply fermat1 (h' + 1) (n + 1) hp
                exact not_dv_of_lt _ _ (Nat.zero_lt_succ n) (lt_p_of_le_h _ _ hn)
            exact gen (h' + 1) (Nat.le_refl _)
        have hle := roots_le (h' + 1 + (h' + 1)) hp 1 (tailL h' (h' + 1 + (h' + 1)))
          (rem (h' + 1 + (h' + 1) + 1) a :: sqL (h' + 1 + (h' + 1) + 1) (h' + 1)) (dv_one_absurd _)
          ⟨hnm, sqL_nodup (h' + 1) hp (h' + 1) (Nat.le_refl _)⟩ hroots
        rw [tailL_length] at hle
        show False
        have hle' : h' + 1 + 1 ≤ h' + 1 := by
          have l := hle; revert l
          show (sqL _ (h' + 1)).length + 1 ≤ h' + 1 → h' + 1 + 1 ≤ h' + 1
          rw [sqL_length]; exact id
        exact Nat.not_succ_le_self _ hle'
  · intro ⟨x, hx⟩
    exact euler_of_sq h a x hp ha hx

/-! ## A list of distinct numbers in 1..n of length n: product n!, sum 1+...+n -/

def prodL : List Nat → Nat
  | [] => 1
  | x :: xs => x * prodL xs

def sumL : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumL xs

def eraseL (w : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => if x = w then xs else x :: eraseL w xs

theorem memL_dec (v : Nat) : ∀ L : List Nat, memL v L ∨ ¬ memL v L
  | [] => Or.inr id
  | x :: xs =>
    match Nat.decEq v x with
    | isTrue e => Or.inl (Or.inl e)
    | isFalse ne =>
      match memL_dec v xs with
      | Or.inl h => Or.inl (Or.inr h)
      | Or.inr h => Or.inr (fun hm =>
          match hm with
          | Or.inl e => ne e
          | Or.inr h' => h h')

theorem eraseL_eq (w x : Nat) (xs : List Nat) (e : x = w) : eraseL w (x :: xs) = xs :=
  ite_eq_left e

theorem eraseL_ne (w x : Nat) (xs : List Nat) (ne : ¬ x = w) :
    eraseL w (x :: xs) = x :: eraseL w xs :=
  ite_eq_right ne

theorem erase_mem (w v : Nat) : ∀ L : List Nat, memL v (eraseL w L) → memL v L
  | [], h => h
  | x :: xs, h =>
    match Nat.decEq x w with
    | isTrue e => by rw [eraseL_eq w x xs e] at h; exact Or.inr h
    | isFalse ne => by
      rw [eraseL_ne w x xs ne] at h
      match h with
      | Or.inl e => exact Or.inl e
      | Or.inr h' => exact Or.inr (erase_mem w v xs h')

theorem erase_ne (w v : Nat) : ∀ L : List Nat, nodupL L → memL v (eraseL w L) → v ≠ w
  | [], _, h => False.elim h
  | x :: xs, ⟨hnm, hnd⟩, h =>
    match Nat.decEq x w with
    | isTrue e => by
      rw [eraseL_eq w x xs e] at h
      intro hv
      rw [hv, ← e] at h
      exact hnm h
    | isFalse ne => by
      rw [eraseL_ne w x xs ne] at h
      match h with
      | Or.inl e => rw [e]; exact ne
      | Or.inr h' => exact erase_ne w v xs hnd h'

theorem erase_nodup (w : Nat) : ∀ L : List Nat, nodupL L → nodupL (eraseL w L)
  | [], _ => True.intro
  | x :: xs, ⟨hnm, hnd⟩ =>
    match Nat.decEq x w with
    | isTrue e => by rw [eraseL_eq w x xs e]; exact hnd
    | isFalse ne => by
      rw [eraseL_ne w x xs ne]
      exact ⟨fun hm => hnm (erase_mem w x xs hm), erase_nodup w xs hnd⟩

theorem erase_count (w : Nat) : ∀ L : List Nat, memL w L →
    (eraseL w L).length + 1 = L.length ∧ prodL L = w * prodL (eraseL w L) ∧
      sumL L = w + sumL (eraseL w L)
  | [], h => False.elim h
  | x :: xs, hm =>
    match Nat.decEq x w with
    | isTrue e => by
      rw [eraseL_eq w x xs e]
      exact ⟨rfl, by rw [← e]; rfl, by rw [← e]; rfl⟩
    | isFalse ne => by
      rw [eraseL_ne w x xs ne]
      match hm with
      | Or.inl e => exact absurd e.symm ne
      | Or.inr h' =>
        have ⟨h1, h2, h3⟩ := erase_count w xs h'
        refine ⟨congrArg Nat.succ h1, ?_, ?_⟩
        · show x * prodL xs = w * (x * prodL (eraseL w xs))
          rw [h2]; exact mul_left_comm' _ _ _
        · show x + sumL xs = w + (x + sumL (eraseL w xs))
          rw [h3]; exact Nat.add_left_comm _ _ _

theorem erase_not_mem (w : Nat) : ∀ L : List Nat, ¬ memL w L → eraseL w L = L
  | [], _ => rfl
  | x :: xs, hn =>
    match Nat.decEq x w with
    | isTrue e => absurd (Or.inl e.symm) hn
    | isFalse ne => by
      rw [eraseL_ne w x xs ne, erase_not_mem w xs (fun h => hn (Or.inr h))]

theorem perm_count : ∀ (n : Nat) (L : List Nat), nodupL L →
    (∀ v, memL v L → 0 < v ∧ v ≤ n) →
    L.length ≤ n ∧
      (L.length = n → prodL L = prod1 n (fun k => k) ∧ sumL L = sum1 n (fun k => k))
  | 0, [], _, _ => ⟨Nat.le_refl 0, fun _ => ⟨rfl, rfl⟩⟩
  | 0, x :: _, _, hb =>
    match hb x (Or.inl rfl) with
    | ⟨h0, hx⟩ => absurd (Nat.lt_of_lt_of_le h0 hx) (Nat.lt_irrefl 0)
  | n + 1, L, hnd, hb => by
    have hb' : ∀ v, memL v (eraseL (n + 1) L) → 0 < v ∧ v ≤ n := fun v hv =>
      match hb v (erase_mem _ _ L hv) with
      | ⟨h0, hle⟩ =>
        ⟨h0, Nat.le_of_lt_succ (lt_of_le_of_ne' v (n + 1) hle (erase_ne (n + 1) v L hnd hv))⟩
    have ih := perm_count n (eraseL (n + 1) L) (erase_nodup (n + 1) L hnd) hb'
    match memL_dec (n + 1) L with
    | Or.inl hm =>
      have ⟨hlen, hprod, hsum⟩ := erase_count (n + 1) L hm
      refine ⟨?_, fun hl => ?_⟩
      · rw [← hlen]; exact Nat.succ_le_succ ih.1
      · have hl' : (eraseL (n + 1) L).length = n := succ_inj' (hlen.trans hl)
        have ⟨p1, s1⟩ := ih.2 hl'
        refine ⟨?_, ?_⟩
        · rw [hprod, p1]; exact nmul_comm _ _
        · rw [hsum, s1]; exact Nat.add_comm _ _
    | Or.inr hn =>
      rw [erase_not_mem (n + 1) L hn] at ih
      refine ⟨Nat.le_succ_of_le ih.1, fun hl => ?_⟩
      have h1 := ih.1
      rw [hl] at h1
      exact absurd h1 (Nat.not_succ_le_self n)

def mkL (f : Nat → Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => f (n + 1) :: mkL f n

theorem mkL_length (f : Nat → Nat) : ∀ n : Nat, (mkL f n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (mkL_length f n)

theorem prodL_mkL (f : Nat → Nat) : ∀ n : Nat, prodL (mkL f n) = prod1 n f
  | 0 => rfl
  | n + 1 => by
    show f (n + 1) * prodL (mkL f n) = prod1 n f * f (n + 1)
    rw [prodL_mkL f n]; exact nmul_comm _ _

theorem sumL_mkL (f : Nat → Nat) : ∀ n : Nat, sumL (mkL f n) = sum1 n f
  | 0 => rfl
  | n + 1 => by
    show f (n + 1) + sumL (mkL f n) = sum1 n f + f (n + 1)
    rw [sumL_mkL f n]; exact Nat.add_comm _ _

theorem mkL_mem (f : Nat → Nat) (v : Nat) : ∀ n : Nat, memL v (mkL f n) →
    ∃ k, 0 < k ∧ k ≤ n ∧ v = f k
  | 0, h => False.elim h
  | n + 1, Or.inl e => ⟨n + 1, Nat.zero_lt_succ n, Nat.le_refl _, e⟩
  | n + 1, Or.inr h =>
    match mkL_mem f v n h with
    | ⟨k, h0, hk, e⟩ => ⟨k, h0, Nat.le_succ_of_le hk, e⟩

theorem mkL_nodup (f : Nat → Nat) : ∀ n : Nat,
    (∀ i j, 0 < i → i < j → j ≤ n → f i ≠ f j) → nodupL (mkL f n)
  | 0, _ => True.intro
  | n + 1, hinj =>
    ⟨fun hm =>
      match mkL_mem f _ n hm with
      | ⟨k, h0, hk, e⟩ => hinj k (n + 1) h0 (Nat.lt_succ_of_le hk) (Nat.le_refl _) e.symm,
      mkL_nodup f n (fun i j h0 hij hj => hinj i j h0 hij (Nat.le_succ_of_le hj))⟩

/-- A map of `1..n` into `1..n` without repeats has the same product and sum
    as the identity. -/
theorem perm_fun (f : Nat → Nat) (n : Nat) (hb : ∀ k, 0 < k → k ≤ n → 0 < f k ∧ f k ≤ n)
    (hinj : ∀ i j, 0 < i → i < j → j ≤ n → f i ≠ f j) :
    prod1 n f = prod1 n (fun k => k) ∧ sum1 n f = sum1 n (fun k => k) := by
  have hpc := perm_count n (mkL f n) (mkL_nodup f n hinj)
    (fun v hv => match mkL_mem f v n hv with
      | ⟨k, h0, hk, e⟩ => by rw [e]; exact hb k h0 hk)
  have ⟨p1, s1⟩ := hpc.2 (mkL_length f n)
  rw [prodL_mkL] at p1
  rw [sumL_mkL] at s1
  exact ⟨p1, s1⟩

/-! ## Floor division -/

/-- Quotient and remainder by `m' + 1`, counting up from 0. -/
def dm (m' : Nat) : Nat → Nat × Nat
  | 0 => (0, 0)
  | n + 1 =>
    if (dm m' n).2 = m' then ((dm m' n).1 + 1, 0) else ((dm m' n).1, (dm m' n).2 + 1)

/-- `fl m' n = ⌊n / (m' + 1)⌋`. -/
def fl (m' n : Nat) : Nat := (dm m' n).1

theorem dm_spec (m' : Nat) : ∀ n : Nat,
    n = (dm m' n).1 * (m' + 1) + (dm m' n).2 ∧ (dm m' n).2 ≤ m'
  | 0 => ⟨by show 0 = 0 * (m' + 1) + 0; rw [nzero_mul], Nat.zero_le _⟩
  | n + 1 => by
    have ⟨ih1, ih2⟩ := dm_spec m' n
    match Nat.decEq (dm m' n).2 m' with
    | isTrue e =>
      have hd : dm m' (n + 1) = ((dm m' n).1 + 1, 0) := ite_eq_left e
      rw [hd]
      refine ⟨?_, Nat.zero_le _⟩
      show n + 1 = ((dm m' n).1 + 1) * (m' + 1) + 0
      rw [nsucc_mul]
      exact congrArg Nat.succ (ih1.trans (congrArg (fun t => (dm m' n).1 * (m' + 1) + t) e))
    | isFalse ne =>
      have hd : dm m' (n + 1) = ((dm m' n).1, (dm m' n).2 + 1) := ite_eq_right ne
      rw [hd]
      exact ⟨congrArg Nat.succ ih1, lt_of_le_of_ne' _ _ ih2 ne⟩

theorem fl_spec (m' n : Nat) : n = fl m' n * (m' + 1) + rem (m' + 1) n := by
  have ⟨h1, h2⟩ := dm_spec m' n
  have ⟨k, hk⟩ := Nat.le.dest h2
  have hr : rem (m' + 1) n = (dm m' n).2 := by
    have hk' : (dm m' n).2 + (k + 1) = m' + 1 := congrArg Nat.succ hk
    rw [h1]
    rw [rem_div m' _ _ k hk']
    rw [← h1]
  rw [hr]
  exact h1

theorem fl_values : fl 6 23 = 3 ∧ fl 4 17 = 3 ∧ fl 2 2 = 0 := ⟨rfl, rfl, rfl⟩

/-! ## Gauss's lemma.  p = h + h + 1, p ∤ a. -/

/-- `a k` reduced mod p. -/
def rk (h a k : Nat) : Nat := rem (h + h + 1) (a * k)
/-- the reduced value folded into `1..h`. -/
def sk (h a k : Nat) : Nat := if rk h a k ≤ h then rk h a k else (h + h + 1) - rk h a k
/-- 1 when `a k` reduces above `p/2`, else 0. -/
def lk (h a k : Nat) : Nat := if rk h a k ≤ h then 0 else 1
/-- μ: how many of `a, 2a, ..., h a` reduce above `p/2`. -/
def mu (h a : Nat) : Nat := sum1 h (lk h a)

theorem rk_cases (h a k : Nat) :
    (rk h a k ≤ h ∧ sk h a k = rk h a k ∧ lk h a k = 0) ∨
    (h < rk h a k ∧ rk h a k + sk h a k = h + h + 1 ∧ lk h a k = 1) :=
  match Nat.lt_or_ge h (rk h a k) with
  | Or.inl hl =>
    have hn : ¬ rk h a k ≤ h := Nat.not_le_of_gt hl
    Or.inr ⟨hl,
      by
        show rk h a k + (if rk h a k ≤ h then rk h a k else (h + h + 1) - rk h a k) = _
        rw [ite_eq_right hn]
        exact add_sub_of_le' _ _ (Nat.le_of_lt (rem_lt' (h + h) (a * k))),
      ite_eq_right hn⟩
  | Or.inr hg => Or.inl ⟨hg, ite_eq_left hg, ite_eq_left hg⟩

theorem rk_pos (h a k : Nat) (hp : Pr (h + h + 1)) (ha : ¬ Dv (h + h + 1) a)
    (h0 : 0 < k) (hk : k ≤ h) : 0 < rk h a k := by
  apply Nat.pos_of_ne_zero
  intro e
  match euclid _ _ _ hp (dv_of_rem_zero (h + h) _ e) with
  | Or.inl hd => exact ha hd
  | Or.inr hd => exact not_dv_of_lt _ _ h0 (lt_p_of_le_h h k hk) hd

theorem sk_bounds (h a k : Nat) (hp : Pr (h + h + 1)) (ha : ¬ Dv (h + h + 1) a)
    (h0 : 0 < k) (hk : k ≤ h) : 0 < sk h a k ∧ sk h a k ≤ h :=
  match rk_cases h a k with
  | Or.inl ⟨hle, hs, _⟩ => by rw [hs]; exact ⟨rk_pos h a k hp ha h0 hk, hle⟩
  | Or.inr ⟨hl, hsum, _⟩ => by
    constructor
    · apply Nat.pos_of_ne_zero
      intro e
      rw [e] at hsum
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (rem_lt' (h + h) (a * k)) (Nat.le_of_eq hsum.symm))
    · apply le_of_add_le_add_left' (h + 1)
      rw [← Nat.add_right_comm h h 1, ← hsum]
      exact Nat.add_le_add_right hl _

theorem rk_sign (h a k : Nat) :
    rem (h + h + 1) (a * k) = rem (h + h + 1) ((h + h) ^ lk h a k * sk h a k) :=
  match rk_cases h a k with
  | Or.inl ⟨_, hs, hl⟩ => by
    rw [hl, hs, Nat.pow_zero, Nat.one_mul]
    exact (rem_idem (h + h) (a * k)).symm
  | Or.inr ⟨_, hsum, hl⟩ => by
    rw [hl, show (h + h) ^ 1 = h + h from Nat.one_mul (h + h)]
    apply Eq.trans (rem_idem (h + h) (a * k)).symm
    apply rem_cancel_add (h + h) _ _ (sk h a k)
    show rem (h + h + 1) (rk h a k + sk h a k) = _
    rw [hsum, ← nsucc_mul, nmul_comm]
    rw [rem_zero_of_dv _ _ (dv_refl _), rem_zero_of_dv _ _ ⟨sk h a k, rfl⟩]

theorem rk_no_eq (h a i j : Nat) (hp : Pr (h + h + 1)) (ha : ¬ Dv (h + h + 1) a)
    (hi : i < j) (hj : j ≤ h) (e : rk h a i = rk h a j) : False := by
  have e2 := rem_cancel_mul (h + h) a i j hp ha e
  rw [rem_of_lt _ _ (lt_p_of_le_h h i (Nat.le_trans (Nat.le_of_lt hi) hj)),
    rem_of_lt _ _ (lt_p_of_le_h h j hj)] at e2
  rw [e2] at hi
  exact Nat.lt_irrefl j hi

theorem rk_no_sum (h a i j : Nat) (hp : Pr (h + h + 1)) (ha : ¬ Dv (h + h + 1) a)
    (h0 : 0 < i) (hi : i ≤ h) (hj : j ≤ h) (e : rk h a i + rk h a j = h + h + 1) : False := by
  have e2 : rem (h + h + 1) (a * i + a * j) = 0 := by
    rw [rem_add_congr2 (h + h) _ (rk h a i) _ (rk h a j) (rem_idem _ _).symm (rem_idem _ _).symm,
      e]
    exact rem_zero_of_dv _ _ (dv_refl _)
  rw [← nleft_distrib] at e2
  match euclid _ _ _ hp (dv_of_rem_zero _ _ e2) with
  | Or.inl hd => exact ha hd
  | Or.inr hd =>
    exact not_dv_of_lt _ _ (Nat.lt_of_lt_of_le h0 (Nat.le_add_right i j))
      (Nat.lt_succ_of_le (Nat.add_le_add hi hj)) hd

theorem sk_inj (h a i j : Nat) (hp : Pr (h + h + 1)) (ha : ¬ Dv (h + h + 1) a)
    (h0 : 0 < i) (hij : i < j) (hj : j ≤ h) : sk h a i ≠ sk h a j := fun e =>
  have hi : i ≤ h := Nat.le_trans (Nat.le_of_lt hij) hj
  have h0j : 0 < j := Nat.lt_trans h0 hij
  match rk_cases h a i, rk_cases h a j with
  | Or.inl ⟨_, hsi, _⟩, Or.inl ⟨_, hsj, _⟩ =>
    rk_no_eq h a i j hp ha hij hj (hsi.symm.trans (e.trans hsj))
  | Or.inr ⟨_, hsi, _⟩, Or.inr ⟨_, hsj, _⟩ =>
    rk_no_eq h a i j hp ha hij hj
      (add_right_cancel' (sk h a i) _ _ (hsi.trans (by rw [e]; exact hsj.symm)))
  | Or.inl ⟨_, hsi, _⟩, Or.inr ⟨_, hsj, _⟩ =>
    rk_no_sum h a j i hp ha h0j hj hi
      (by rw [← hsi, e]; exact hsj)
  | Or.inr ⟨_, hsi, _⟩, Or.inl ⟨_, hsj, _⟩ =>
    rk_no_sum h a i j hp ha h0 hi hj
      (by rw [← hsj, ← e]; exact hsi)

theorem neg_sq (m'' : Nat) : rem (m'' + 1 + 1) ((m'' + 1) * (m'' + 1)) = 1 := by
  have e : (m'' + 1) * (m'' + 1) = m'' * (m'' + 1 + 1) + 1 := by rw [nsucc_mul]; rfl
  rw [e, rem_add_mul (m'' + 1) 1 m'']
  exact rem_one (m'' + 1) (Nat.zero_lt_succ m'')

theorem neg_sq' (h : Nat) (hp : Pr (h + h + 1)) : rem (h + h + 1) ((h + h) * (h + h)) = 1 :=
  match h, hp with
  | 0, hp => absurd (h_pos 0 hp) (Nat.lt_irrefl 0)
  | h' + 1, _ => neg_sq (h' + 1 + h')

theorem neg_pow_even (h n : Nat) (hp : Pr (h + h + 1)) : rem (h + h + 1) ((h + h) ^ (n + n)) = 1 := by
  rw [← sq_pow, rem_pow_congr (h + h) _ 1 (by rw [neg_sq' h hp]; exact (rem_one _ (hh_pos h hp)).symm),
    Nat.one_pow]
  exact rem_one _ (hh_pos h hp)

theorem neg_pow_odd (h n : Nat) (hp : Pr (h + h + 1)) :
    rem (h + h + 1) ((h + h) ^ (n + n + 1)) = h + h := by
  show rem (h + h + 1) ((h + h) ^ (n + n) * (h + h)) = h + h
  rw [rem_mul_congr (h + h) _ 1 _ (by rw [neg_pow_even h n hp]; exact (rem_one _ (hh_pos h hp)).symm),
    Nat.one_mul]
  exact rem_of_lt _ _ (Nat.lt_succ_self _)

/-- `a^h ≡ (-1)^μ`, with `-1` written `p - 1 = h + h`. -/
theorem gauss_pow (h a : Nat) (hp : Pr (h + h + 1)) (ha : ¬ Dv (h + h + 1) a) :
    rem (h + h + 1) (a ^ h) = rem (h + h + 1) ((h + h) ^ mu h a) := by
  have hperm := perm_fun (sk h a) h (fun k h0 hk => sk_bounds h a k hp ha h0 hk)
    (fun i j h0 hij hj => sk_inj h a i j hp ha h0 hij hj)
  have hprod : rem (h + h + 1) (prod1 h (fun k => a * k))
      = rem (h + h + 1) ((h + h) ^ mu h a * prod1 h (fun k => k)) := by
    rw [rem_prod1_congr (h + h) _ (fun k => (h + h) ^ lk h a k * sk h a k) h
      (fun k _ _ => rk_sign h a k)]
    rw [prod1_mul h (fun k => (h + h) ^ lk h a k) (sk h a), prod1_pow, hperm.1]
    rfl
  have hl : prod1 h (fun k => a * k) = a ^ h * prod1 h (fun k => k) := by
    rw [prod1_mul h (fun _ => a) (fun k => k), prod1_const]
  rw [hl, nmul_comm (a ^ h), nmul_comm ((h + h) ^ mu h a)] at hprod
  exact rem_cancel_mul (h + h) _ _ _ hp
    (not_dv_prod1 _ hp _ h (fun k h0 hk => not_dv_of_lt _ _ h0 (lt_p_of_le_h h k hk))) hprod

theorem par_one_ne (h : Nat) (e : h + h = 1) : False := by
  have e2 := congrArg par e
  rw [par_double] at e2
  exact Bool.noConfusion e2

/-- **Gauss's lemma.** For `p ∤ a`: `a` is a square mod p exactly when μ is even,
    i.e. `(a|p) = (-1)^μ`. -/
theorem gauss_lemma (h a : Nat) (hp : Pr (h + h + 1)) (ha : ¬ Dv (h + h + 1) a) :
    (∃ x, rem (h + h + 1) (x * x) = rem (h + h + 1) a) ↔ par (mu h a) = false := by
  have key : rem (h + h + 1) (a ^ h) = 1 ↔ par (mu h a) = false := by
    rw [gauss_pow h a hp ha]
    have hs := par_split (mu h a)
    constructor
    · intro e
      revert hs
      cases par (mu h a) with
      | false => intro _; rfl
      | true =>
        intro hs
        have ⟨n, hn⟩ := hs.2 rfl
        rw [hn, neg_pow_odd h n hp] at e
        exact False.elim (par_one_ne h e)
    · intro hf
      have ⟨n, hn⟩ := hs.1 hf
      rw [hn]
      exact neg_pow_even h n hp
  exact (euler_iff h a hp ha).symm.trans key

/-! ## Eisenstein: μ has the parity of Σ ⌊a k / p⌋ (a odd) -/

theorem bx_solve (x y z : Bool) (h : y = bx x (bx y z)) : x = z := by
  cases x <;> cases y <;> cases z <;> first | rfl | exact Bool.noConfusion h

theorem par_p (h : Nat) : par (h + h + 1) = true := by
  rw [par_add, par_double]; rfl

theorem eisenstein_par (h a : Nat) (hp : Pr (h + h + 1)) (ha : ¬ Dv (h + h + 1) a)
    (hodd : par a = true) :
    par (sum1 h (fun k => fl (h + h) (a * k))) = par (mu h a) := by
  have hperm := perm_fun (sk h a) h (fun k h0 hk => sk_bounds h a k hp ha h0 hk)
    (fun i j h0 hij hj => sk_inj h a i j hp ha h0 hij hj)
  -- a S = p F + R
  have h1 : a * sum1 h (fun k => k)
      = (h + h + 1) * sum1 h (fun k => fl (h + h) (a * k)) + sum1 h (rk h a) := by
    rw [sum1_mul_left, sum1_mul_left, ← sum1_add]
    apply sum1_ext
    intro k _ _
    show a * k = (h + h + 1) * fl (h + h) (a * k) + rem (h + h + 1) (a * k)
    rw [nmul_comm (h + h + 1)]
    exact fl_spec (h + h) (a * k)
  -- R + 2X = S + p μ
  have h2 : sum1 h (rk h a) + (sum1 h (fun k => lk h a k * sk h a k)
      + sum1 h (fun k => lk h a k * sk h a k))
      = sum1 h (fun k => k) + (h + h + 1) * mu h a := by
    rw [← sum1_add, ← sum1_add, ← hperm.2]
    show _ = sum1 h (sk h a) + (h + h + 1) * sum1 h (lk h a)
    rw [sum1_mul_left, ← sum1_add]
    apply sum1_ext
    intro k _ _
    show rk h a k + (lk h a k * sk h a k + lk h a k * sk h a k)
      = sk h a k + (h + h + 1) * lk h a k
    match rk_cases h a k with
    | Or.inl ⟨_, hs, hl⟩ =>
      rw [hl, hs, nzero_mul, Nat.mul_zero]
    | Or.inr ⟨_, hsum, hl⟩ =>
      rw [hl, Nat.one_mul, Nat.mul_one, ← Nat.add_assoc, hsum]
      exact Nat.add_comm _ _
  have p1 := congrArg par h1
  have p2 := congrArg par h2
  rw [par_mul, hodd, par_add, par_mul, par_p] at p1
  rw [par_add, par_double, bx_false, par_add, par_mul, par_p] at p2
  rw [p2] at p1
  exact bx_solve _ _ _ p1

/-- Gauss and Eisenstein together: for odd `a` with `p ∤ a`,
    `a` is a square mod p exactly when `Σ_{k=1}^{h} ⌊a k / p⌋` is even. -/
theorem qr_by_floor (h a : Nat) (hp : Pr (h + h + 1)) (ha : ¬ Dv (h + h + 1) a)
    (hodd : par a = true) :
    (∃ x, rem (h + h + 1) (x * x) = rem (h + h + 1) a) ↔
      par (sum1 h (fun k => fl (h + h) (a * k))) = false := by
  rw [eisenstein_par h a hp ha hodd]
  exact gauss_lemma h a hp ha

/-! ## Eisenstein's lattice count -/

/-- `[a < b]` as 0 or 1. -/
def ltI (a b : Nat) : Nat := if a < b then 1 else 0

theorem ltI_one (a b : Nat) (h : a < b) : ltI a b = 1 := ite_eq_left h

theorem ltI_zero (a b : Nat) (h : b ≤ a) : ltI a b = 0 := ite_eq_right (Nat.not_lt_of_le h)

theorem ltI_add (a b : Nat) (hne : a ≠ b) : ltI a b + ltI b a = 1 :=
  match Nat.lt_or_ge a b with
  | Or.inl hl => by rw [ltI_one a b hl, ltI_zero b a (Nat.le_of_lt hl)]
  | Or.inr hg => by
    rw [ltI_zero a b hg, ltI_one b a (lt_of_le_of_ne' b a hg (fun e => hne e.symm))]

theorem count_low (m' N Q r : Nat) (hN : N = Q * (m' + 1) + r) (hr : 0 < r) :
    ∀ Y : Nat, Y ≤ Q → sum1 Y (fun y => ltI ((m' + 1) * y) N) = Y
  | 0, _ => rfl
  | Y + 1, hY => by
    show sum1 Y (fun y => ltI ((m' + 1) * y) N) + ltI ((m' + 1) * (Y + 1)) N = Y + 1
    rw [count_low m' N Q r hN hr Y (Nat.le_of_succ_le hY), ltI_one]
    rw [hN, nmul_comm (m' + 1) (Y + 1)]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (m' + 1) hY) (Nat.lt_add_of_pos_right hr)

theorem count_high (m' N Q r : Nat) (hN : N = Q * (m' + 1) + r) (hr0 : 0 < r)
    (hr : r < m' + 1) : ∀ j : Nat, sum1 (Q + j) (fun y => ltI ((m' + 1) * y) N) = Q
  | 0 => count_low m' N Q r hN hr0 Q (Nat.le_refl Q)
  | j + 1 => by
    show sum1 (Q + j) (fun y => ltI ((m' + 1) * y) N) + ltI ((m' + 1) * (Q + j + 1)) N = Q
    rw [count_high m' N Q r hN hr0 hr j, ltI_zero]
    · rfl
    rw [hN, nmul_comm (m' + 1) (Q + j + 1)]
    apply Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt hr) _)
    rw [← nsucc_mul]
    exact Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.le_add_right Q j))

/-- `⌊N/m⌋` counts the `y` in `1..Y` with `m y < N`, once `⌊N/m⌋ ≤ Y` and `m ∤ N`. -/
theorem fl_count (m' N Y : Nat) (hr0 : rem (m' + 1) N ≠ 0) (hY : fl m' N ≤ Y) :
    sum1 Y (fun y => ltI ((m' + 1) * y) N) = fl m' N :=
  match Nat.le.dest hY with
  | ⟨j, hj⟩ => by
    rw [← hj]
    exact count_high m' N (fl m' N) (rem (m' + 1) N) (fl_spec m' N)
      (Nat.pos_of_ne_zero hr0) (rem_lt' m' N) j

theorem double_inj (h g : Nat) (e : h + h = g + g) : h = g :=
  match Nat.lt_trichotomy h g with
  | Or.inl hl => absurd (Nat.lt_of_lt_of_le (Nat.add_lt_add hl hl) (Nat.le_of_eq e.symm))
      (Nat.lt_irrefl _)
  | Or.inr (Or.inl he) => he
  | Or.inr (Or.inr hl) => absurd (Nat.lt_of_lt_of_le (Nat.add_lt_add hl hl) (Nat.le_of_eq e))
      (Nat.lt_irrefl _)

theorem not_dv_qx (h g x : Nat) (hp : Pr (h + h + 1)) (hq : Pr (g + g + 1)) (hne : h ≠ g)
    (h0 : 0 < x) (hx : x ≤ h) : ¬ Dv (h + h + 1) ((g + g + 1) * x) := fun hd =>
  match euclid _ _ _ hp hd with
  | Or.inr hdx => not_dv_of_lt _ _ h0 (lt_p_of_le_h h x hx) hdx
  | Or.inl hdq =>
    match hq.2 _ hdq with
    | Or.inl e1 => by
      have e2 : h + h = 0 := succ_inj' e1
      have l := hh_pos h hp
      rw [e2] at l
      exact Nat.lt_irrefl 0 l
    | Or.inr e2 => hne (double_inj h g (succ_inj' e2))

theorem fl_le (h g x : Nat) (hx : x ≤ h) : fl (h + h) ((g + g + 1) * x) ≤ g :=
  match Nat.lt_or_ge g (fl (h + h) ((g + g + 1) * x)) with
  | Or.inr hge => hge
  | Or.inl hlt => by
    have e := fl_spec (h + h) ((g + g + 1) * x)
    have i1 : g + (h + h + 1) = h + (h + g + 1) :=
      congrArg Nat.succ ((Nat.add_comm g (h + h)).trans (Nat.add_assoc h h g))
    have i2 : (g + 1) * (h + h + 1) = (g + g + 1) * h + (h + g + 1) := by
      rw [nsucc_mul g, nsucc_mul (g + g) h, nright_distrib g g h]
      show g * (h + h) + g + (h + h + 1) = g * h + g * h + h + (h + g + 1)
      rw [nleft_distrib g h h, Nat.add_assoc (g * h + g * h) g, Nat.add_assoc (g * h + g * h) h, i1]
    have c1 : (g + 1) * (h + h + 1) ≤ (g + g + 1) * h :=
      Nat.le_trans (Nat.mul_le_mul_right _ hlt)
        (Nat.le_trans (Nat.le_add_right _ (rem (h + h + 1) ((g + g + 1) * x)))
          (Nat.le_trans (Nat.le_of_eq e.symm) (Nat.mul_le_mul_left _ hx)))
    rw [i2] at c1
    exact absurd (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ _)) c1)
      (Nat.lt_irrefl _)

theorem fl_as_count (h g x : Nat) (hp : Pr (h + h + 1)) (hq : Pr (g + g + 1)) (hne : h ≠ g)
    (h0 : 0 < x) (hx : x ≤ h) :
    fl (h + h) ((g + g + 1) * x) = sum1 g (fun y => ltI ((h + h + 1) * y) ((g + g + 1) * x)) :=
  (fl_count (h + h) _ g (fun e => not_dv_qx h g x hp hq hne h0 hx (dv_of_rem_zero _ _ e))
    (fl_le h g x hx)).symm

/-- **Eisenstein's lattice count.**
    `Σ_{k=1}^{h} ⌊k q/p⌋ + Σ_{k=1}^{g} ⌊k p/q⌋ = h g`. -/
theorem lattice (h g : Nat) (hp : Pr (h + h + 1)) (hq : Pr (g + g + 1)) (hne : h ≠ g) :
    sum1 h (fun x => fl (h + h) ((g + g + 1) * x)) + sum1 g (fun y => fl (g + g) ((h + h + 1) * y))
      = h * g :=
  calc sum1 h (fun x => fl (h + h) ((g + g + 1) * x)) + sum1 g (fun y => fl (g + g) ((h + h + 1) * y))
      = sum1 h (fun x => sum1 g (fun y => ltI ((h + h + 1) * y) ((g + g + 1) * x)))
        + sum1 g (fun y => sum1 h (fun x => ltI ((g + g + 1) * x) ((h + h + 1) * y))) := by
        rw [sum1_ext h _ _ (fun x h0 hx => fl_as_count h g x hp hq hne h0 hx),
          sum1_ext g _ _ (fun y h0 hy => fl_as_count g h y hq hp (fun e => hne e.symm) h0 hy)]
    _ = sum1 h (fun x => sum1 g (fun y => ltI ((h + h + 1) * y) ((g + g + 1) * x)))
        + sum1 h (fun x => sum1 g (fun y => ltI ((g + g + 1) * x) ((h + h + 1) * y))) :=
        congrArg (fun t => sum1 h (fun x => sum1 g (fun y => ltI ((h + h + 1) * y) ((g + g + 1) * x))) + t)
          (sum1_swap (fun x y => ltI ((g + g + 1) * x) ((h + h + 1) * y)) g h).symm
    _ = sum1 h (fun x => sum1 g (fun y => ltI ((h + h + 1) * y) ((g + g + 1) * x))
          + sum1 g (fun y => ltI ((g + g + 1) * x) ((h + h + 1) * y))) := (sum1_add h _ _).symm
    _ = sum1 h (fun x => sum1 g (fun y => ltI ((h + h + 1) * y) ((g + g + 1) * x)
          + ltI ((g + g + 1) * x) ((h + h + 1) * y))) :=
        sum1_ext h _ _ (fun x _ _ => (sum1_add g _ _).symm)
    _ = sum1 h (fun _ => sum1 g (fun _ => 1)) :=
        sum1_ext h _ _ (fun x h0 hx => sum1_ext g _ _ (fun y _ _ =>
          ltI_add _ _ (fun e => not_dv_qx h g x hp hq hne h0 hx
            ⟨y, e.symm.trans (nmul_comm _ _)⟩)))
    _ = h * g := by rw [sum1_const g 1, sum1_const h, Nat.mul_one]

/-! ## Quadratic reciprocity -/

theorem beq_refl' : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beq_refl' n

def sqS (m a : Nat) : Nat → Bool
  | 0 => Nat.beq (rem m (0 * 0)) (rem m a)
  | n + 1 => sqS m a n || Nat.beq (rem m ((n + 1) * (n + 1))) (rem m a)

/-- The Legendre symbol as a Boolean: `true` for +1 (a square mod m),
    `false` for -1. -/
def legB (m a : Nat) : Bool := sqS m a m

theorem or_true_cases (b c : Bool) (h : (b || c) = true) : b = true ∨ c = true := by
  cases b <;> cases c <;> first | exact Or.inl rfl | exact Or.inr rfl | exact Bool.noConfusion h

theorem or_true_right (b : Bool) : (b || true) = true := by cases b <;> rfl

theorem sqS_sound (m a : Nat) : ∀ n : Nat, sqS m a n = true → ∃ x, rem m (x * x) = rem m a
  | 0, h => ⟨0, Nat.eq_of_beq_eq_true h⟩
  | n + 1, h =>
    match or_true_cases _ _ h with
    | Or.inl h1 => sqS_sound m a n h1
    | Or.inr h2 => ⟨n + 1, Nat.eq_of_beq_eq_true h2⟩

theorem sqS_complete (m a : Nat) : ∀ n x : Nat, x ≤ n → rem m (x * x) = rem m a →
    sqS m a n = true
  | 0, x, hx, e => by
    have x0 : x = 0 := Nat.le_antisymm hx (Nat.zero_le x)
    rw [x0] at e
    show Nat.beq (rem m (0 * 0)) (rem m a) = true
    rw [e]; exact beq_refl' _
  | n + 1, x, hx, e =>
    match Nat.eq_or_lt_of_le hx with
    | Or.inl ex => by
      show (sqS m a n || Nat.beq (rem m ((n + 1) * (n + 1))) (rem m a)) = true
      rw [← ex, e, beq_refl']
      exact or_true_right _
    | Or.inr lx => by
      show (sqS m a n || Nat.beq (rem m ((n + 1) * (n + 1))) (rem m a)) = true
      rw [sqS_complete m a n x (Nat.le_of_lt_succ lx) e]
      rfl

theorem legB_iff (m' a : Nat) :
    legB (m' + 1) a = true ↔ ∃ x, rem (m' + 1) (x * x) = rem (m' + 1) a :=
  ⟨sqS_sound (m' + 1) a (m' + 1), fun ⟨x, e⟩ =>
    sqS_complete (m' + 1) a (m' + 1) (rem (m' + 1) x) (Nat.le_of_lt (rem_lt' m' x))
      ((rem_mul_congr2 m' _ _ _ _ (rem_idem m' x) (rem_idem m' x)).trans e)⟩

theorem b_of_iff (x y : Bool) (h : x = true ↔ y = false) : x = !y := by
  cases x <;> cases y
  · exact absurd (h.mpr rfl) (fun e => Bool.noConfusion e)
  · rfl
  · rfl
  · exact absurd (h.mp rfl) (fun e => Bool.noConfusion e)

/-- **Quadratic reciprocity.** For distinct odd primes `p = 2h+1`, `q = 2g+1`
    (written `h + h + 1`, `g + g + 1`):
    `(p|q)(q|p) = (-1)^(h g)`, with the product of signs read as
    "different" (`bx` = exclusive or) and `(-1)^n` read as `par n`. -/
theorem qr_law (h g : Nat) (hp : Pr (h + h + 1)) (hq : Pr (g + g + 1)) (hne : h ≠ g) :
    bx (legB (h + h + 1) (g + g + 1)) (legB (g + g + 1) (h + h + 1)) = par (h * g) := by
  have nq : ¬ Dv (h + h + 1) (g + g + 1) := fun hd =>
    not_dv_qx h g 1 hp hq hne Nat.zero_lt_one (h_pos h hp) (by rw [Nat.mul_one]; exact hd)
  have np : ¬ Dv (g + g + 1) (h + h + 1) := fun hd =>
    not_dv_qx g h 1 hq hp (fun e => hne e.symm) Nat.zero_lt_one (h_pos g hq)
      (by rw [Nat.mul_one]; exact hd)
  have hA := (legB_iff (h + h) (g + g + 1)).trans (qr_by_floor h (g + g + 1) hp nq (par_p g))
  have hB := (legB_iff (g + g) (h + h + 1)).trans (qr_by_floor g (h + h + 1) hq np (par_p h))
  rw [b_of_iff _ _ hA, b_of_iff _ _ hB, ← lattice h g hp hq hne, par_add]
  cases par (sum1 h (fun k => fl (h + h) ((g + g + 1) * k))) <;>
    cases par (sum1 g (fun k => fl (g + g) ((h + h + 1) * k))) <;> rfl

/-- The same, as a statement about squares: `q` is a square mod `p` exactly as
    `p` is a square mod `q`, unless both `h` and `g` are odd. -/
theorem iff_bx (a b : Bool) : ((a = true ↔ b = true) ↔ bx a b = false) := by
  cases a <;> cases b
  · exact ⟨fun _ => rfl, fun _ => Iff.rfl⟩
  · exact ⟨fun h => absurd (h.mpr rfl) (fun e => Bool.noConfusion e), fun e => Bool.noConfusion e⟩
  · exact ⟨fun h => absurd (h.mp rfl) (fun e => Bool.noConfusion e), fun e => Bool.noConfusion e⟩
  · exact ⟨fun _ => rfl, fun _ => Iff.rfl⟩

theorem qr_law_iff (h g : Nat) (hp : Pr (h + h + 1)) (hq : Pr (g + g + 1)) (hne : h ≠ g) :
    ((∃ x, rem (h + h + 1) (x * x) = rem (h + h + 1) (g + g + 1)) ↔
      (∃ y, rem (g + g + 1) (y * y) = rem (g + g + 1) (h + h + 1))) ↔ par (h * g) = false := by
  have e := iff_bx (legB (h + h + 1) (g + g + 1)) (legB (g + g + 1) (h + h + 1))
  rw [qr_law h g hp hq hne] at e
  have iA := legB_iff (h + h) (g + g + 1)
  have iB := legB_iff (g + g) (h + h + 1)
  exact ⟨fun hAB => e.mp ⟨fun a => iB.mpr (hAB.mp (iA.mp a)), fun b => iA.mpr (hAB.mpr (iB.mp b))⟩,
    fun hf => ⟨fun a => iB.mp ((e.mpr hf).mp (iA.mpr a)), fun b => iA.mp ((e.mpr hf).mpr (iB.mpr b))⟩⟩

/-! ## Checks by computation -/

set_option maxRecDepth 100000 in
theorem leg_values : legB 7 2 = true ∧ legB 7 3 = false ∧ legB 11 5 = true ∧ legB 11 2 = false :=
  ⟨rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 100000 in
theorem qr_example : bx (legB 7 11) (legB 11 7) = par (3 * 5) := rfl

end QRChain
#print axioms QRChain.add_left_cancel'
#print axioms QRChain.add_right_cancel'
#print axioms QRChain.le_of_add_le_add_left'
#print axioms QRChain.lt_of_add_lt_add_left'
#print axioms QRChain.add_sub_of_le'
#print axioms QRChain.lt_irrefl_of_le
#print axioms QRChain.eq_zero_of_add_eq_self
#print axioms QRChain.lt_of_le_of_ne'
#print axioms QRChain.par_add
#print axioms QRChain.par_mul
#print axioms QRChain.par_double
#print axioms QRChain.par_split
#print axioms QRChain.bx_self
#print axioms QRChain.bx_false
#print axioms QRChain.bx_comm
#print axioms QRChain.bx_assoc
#print axioms QRChain.sum1_ext
#print axioms QRChain.prod1_ext
#print axioms QRChain.sum1_add
#print axioms QRChain.sum1_mul_left
#print axioms QRChain.sum1_const
#print axioms QRChain.sum1_swap
#print axioms QRChain.prod1_mul
#print axioms QRChain.pow_add'
#print axioms QRChain.pow_mul'
#print axioms QRChain.prod1_const
#print axioms QRChain.prod1_pow
#print axioms QRChain.rem_of_lt
#print axioms QRChain.rem_lt'
#print axioms QRChain.rem_zero_of_dv
#print axioms QRChain.dv_of_rem_zero
#print axioms QRChain.rem_mul_left
#print axioms QRChain.rem_mul_congr
#print axioms QRChain.rem_mul_congr'
#print axioms QRChain.rem_mul_congr2
#print axioms QRChain.rem_add_congr'
#print axioms QRChain.rem_add_congr2
#print axioms QRChain.rem_pow_congr
#print axioms QRChain.rem_cancel_add
#print axioms QRChain.dv_of_rem_add
#print axioms QRChain.rem_add_dv
#print axioms QRChain.rem_prod1_congr
#print axioms QRChain.euclid
#print axioms QRChain.eq_zero_of_dv_lt
#print axioms QRChain.not_dv_of_lt
#print axioms QRChain.not_dv_prod1
#print axioms QRChain.cancel_core
#print axioms QRChain.rem_cancel_mul
#print axioms QRChain.allL_mono
#print axioms QRChain.qd_length
#print axioms QRChain.qd_spec
#print axioms QRChain.root_quot
#print axioms QRChain.roots_le_n
#print axioms QRChain.roots_le
#print axioms QRChain.h_pos
#print axioms QRChain.rem_one
#print axioms QRChain.hh_pos
#print axioms QRChain.fermat1
#print axioms QRChain.sq_pow
#print axioms QRChain.sq_one
#print axioms QRChain.euler_pm
#print axioms QRChain.euler_of_sq
#print axioms QRChain.tailL_length
#print axioms QRChain.ev_tailL
#print axioms QRChain.sqL_length
#print axioms QRChain.sqL_mem
#print axioms QRChain.sq_expand
#print axioms QRChain.lt_p_of_le_h
#print axioms QRChain.sq_distinct
#print axioms QRChain.sqL_nodup
#print axioms QRChain.root_of_pow
#print axioms QRChain.sq_search
#print axioms QRChain.euler_iff
#print axioms QRChain.memL_dec
#print axioms QRChain.eraseL_eq
#print axioms QRChain.eraseL_ne
#print axioms QRChain.erase_mem
#print axioms QRChain.erase_ne
#print axioms QRChain.erase_nodup
#print axioms QRChain.erase_count
#print axioms QRChain.erase_not_mem
#print axioms QRChain.perm_count
#print axioms QRChain.mkL_length
#print axioms QRChain.prodL_mkL
#print axioms QRChain.sumL_mkL
#print axioms QRChain.mkL_mem
#print axioms QRChain.mkL_nodup
#print axioms QRChain.perm_fun
#print axioms QRChain.dm_spec
#print axioms QRChain.fl_spec
#print axioms QRChain.fl_values
#print axioms QRChain.rk_cases
#print axioms QRChain.rk_pos
#print axioms QRChain.sk_bounds
#print axioms QRChain.rk_sign
#print axioms QRChain.rk_no_eq
#print axioms QRChain.rk_no_sum
#print axioms QRChain.sk_inj
#print axioms QRChain.neg_sq
#print axioms QRChain.neg_sq'
#print axioms QRChain.neg_pow_even
#print axioms QRChain.neg_pow_odd
#print axioms QRChain.gauss_pow
#print axioms QRChain.par_one_ne
#print axioms QRChain.gauss_lemma
#print axioms QRChain.bx_solve
#print axioms QRChain.beq_refl'
#print axioms QRChain.par_p
#print axioms QRChain.eisenstein_par
#print axioms QRChain.qr_by_floor
#print axioms QRChain.ltI_one
#print axioms QRChain.ltI_zero
#print axioms QRChain.ltI_add
#print axioms QRChain.count_low
#print axioms QRChain.count_high
#print axioms QRChain.fl_count
#print axioms QRChain.double_inj
#print axioms QRChain.not_dv_qx
#print axioms QRChain.fl_le
#print axioms QRChain.fl_as_count
#print axioms QRChain.lattice
#print axioms QRChain.or_true_cases
#print axioms QRChain.or_true_right
#print axioms QRChain.sqS_sound
#print axioms QRChain.sqS_complete
#print axioms QRChain.legB_iff
#print axioms QRChain.b_of_iff
#print axioms QRChain.qr_law
#print axioms QRChain.iff_bx
#print axioms QRChain.qr_law_iff
#print axioms QRChain.leg_values
#print axioms QRChain.qr_example
