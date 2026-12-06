/-
  FrobChain.lean
  Frobenius and Fermat for every prime p (links 40-41).

  Lean 4 core plus FTAChain. Proofs are hand-written terms and plain
  rewriting; no omega / simp / ring / decide / norm_num / linarith.
  Divisibility and congruence are FTAChain's `Dv` and `rem`.

  Proved here:
    C_self, C_one, C_gt     basic values of the Pascal binomial
    absorb'                 (k+1) * C (n+1) (k+1) = (n+1) * C n k
    absorb                  0 < k ≤ n → k * C n k = n * C (n-1) (k-1)
    prime_dvd_C             prime p, 0 < k < p → p ∣ C p k
    binom                   (x+y)^n = Σ_{k ≤ n} C n k * x^k * y^(n-k)
    frob                    (x+y)^p ≡ x^p + y^p  (mod p)
    fermat                  x^p ≡ x  (mod p)
-/
import W1.FTAChain

namespace FrobChain
open FTAChain

/-! ## The binomial coefficient, by Pascal's rule -/

def C : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => C n k + C n (k + 1)

theorem C_zero_right (n : Nat) : C n 0 = 1 := by
  cases n <;> rfl

theorem C_succ_succ (n k : Nat) : C (n + 1) (k + 1) = C n k + C n (k + 1) := rfl

theorem C_gt : ∀ n k : Nat, C n (n + k + 1) = 0
  | 0, _ => rfl
  | n + 1, k => by
    show C n (n + 1 + k) + C n (n + 1 + k + 1) = 0
    rw [Nat.succ_add n k, C_gt n k, nzero_add]
    exact C_gt n (k + 1)

theorem C_self : ∀ n : Nat, C n n = 1
  | 0 => rfl
  | n + 1 => by
    show C n n + C n (n + 0 + 1) = 1
    rw [C_self n, C_gt n 0]

theorem C_one : ∀ n : Nat, C n 1 = n
  | 0 => rfl
  | n + 1 => by
    show C n 0 + C n 1 = n + 1
    rw [C_zero_right n, C_one n]
    exact Nat.add_comm 1 n

/-! ## The absorption identity -/

theorem absorb' : ∀ n k : Nat, (k + 1) * C (n + 1) (k + 1) = (n + 1) * C n k
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | n + 1, k => by
    show (k + 1) * (C (n + 1) k + C (n + 1) (k + 1)) = (n + 1 + 1) * C (n + 1) k
    rw [nleft_distrib, absorb' n k]
    cases k with
    | zero =>
      show 1 * C (n + 1) 0 + (n + 1) * C n 0 = (n + 1 + 1) * C (n + 1) 0
      rw [C_zero_right, C_zero_right, Nat.one_mul, Nat.mul_one, Nat.mul_one]
      exact Nat.add_comm 1 (n + 1)
    | succ j =>
      rw [nsucc_mul (j + 1), absorb' n j, nsucc_mul (n + 1), C_succ_succ n j,
        nleft_distrib]
      exact nadd_right_comm _ _ _

theorem absorb (n k : Nat) (h0 : 0 < k) (hk : k ≤ n) :
    k * C n k = n * C (n - 1) (k - 1) :=
  match n, k, h0, hk with
  | _, 0, h0, _ => absurd h0 (Nat.lt_irrefl 0)
  | 0, _ + 1, _, hk => absurd hk (Nat.not_succ_le_zero _)
  | n + 1, k + 1, _, _ => absorb' n k

/-! ## A prime divides the inner binomials -/

theorem dv_mul_right (d x h : Nat) (hx : Dv d x) : Dv d (x * h) :=
  match hx with
  | ⟨q, hq⟩ =>
    ⟨h * q, by rw [hq, nmul_comm (q * d) h, nmul_assoc]⟩

theorem prime_dvd_C (p k : Nat) (hp : Pr p) (h0 : 0 < k) (hk : k < p) : Dv p (C p k) :=
  match hp, k, h0, hk with
  | _, 0, h0, _ => absurd h0 (Nat.lt_irrefl 0)
  | ⟨⟨j, hj⟩, hpr⟩, a + 1, _, hk => by
    subst hj
    have hpr' : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1 := hpr
    have hab : Dv (j + 1 + 1) ((a + 1) * C (j + 1 + 1) (a + 1)) :=
      ⟨C (j + 1) a, by rw [absorb' (j + 1) a]; exact nmul_comm _ _⟩
    match euclid_core j a (C (j + 1 + 1) (a + 1)) hpr' hab with
    | Or.inr h => exact h
    | Or.inl h =>
      match dv_le (j + 1 + 1) a h with
      | ⟨e, he⟩ =>
        exact absurd (Nat.lt_of_le_of_lt (Nat.le.intro he) hk) (Nat.lt_irrefl _)

/-! ## Finite sums -/

def sumTo : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumTo n f + f n

theorem sum_ext : ∀ (n : Nat) (f g : Nat → Nat), (∀ k, k < n → f k = g k) →
    sumTo n f = sumTo n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    show sumTo n f + f n = sumTo n g + g n
    rw [sum_ext n f g (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

theorem sum_add : ∀ (n : Nat) (f g : Nat → Nat),
    sumTo n (fun k => f k + g k) = sumTo n f + sumTo n g
  | 0, _, _ => rfl
  | n + 1, f, g => by
    show sumTo n (fun k => f k + g k) + (f n + g n) = (sumTo n f + f n) + (sumTo n g + g n)
    rw [sum_add n f g]
    exact mid4 _ _ _ _

theorem sum_mul : ∀ (n : Nat) (f : Nat → Nat) (c : Nat),
    sumTo n f * c = sumTo n (fun k => f k * c)
  | 0, _, c => nzero_mul c
  | n + 1, f, c => by
    show (sumTo n f + f n) * c = sumTo n (fun k => f k * c) + f n * c
    rw [nright_distrib, sum_mul n f c]

theorem sum_shift : ∀ (n : Nat) (f : Nat → Nat),
    sumTo (n + 1) f = f 0 + sumTo n (fun k => f (k + 1))
  | 0, f => nzero_add (f 0)
  | n + 1, f => by
    show sumTo (n + 1) f + f (n + 1) = f 0 + (sumTo n (fun k => f (k + 1)) + f (n + 1))
    rw [sum_shift n f]
    exact nadd_assoc _ _ _

/-! ## The binomial theorem -/

theorem sub_succ_add : ∀ n k : Nat, k < n → n - (k + 1) + 1 = n - k
  | 0, k, h => absurd h (Nat.not_lt_zero k)
  | _ + 1, 0, _ => rfl
  | n + 1, k + 1, h => by
    rw [Nat.succ_sub_succ, Nat.succ_sub_succ]
    exact sub_succ_add n k (Nat.lt_of_succ_lt_succ h)

theorem mul_swap3 (a b c x : Nat) : a * b * c * x = a * (b * x) * c := by
  rw [nmul_assoc a b c, nmul_assoc a (b * c) x, nmul_assoc b c x, nmul_comm c x,
    ← nmul_assoc b x c, ← nmul_assoc a (b * x) c]

theorem binom (x y : Nat) : ∀ n : Nat,
    (x + y) ^ n = sumTo (n + 1) (fun k => C n k * x ^ k * y ^ (n - k))
  | 0 => rfl
  | n + 1 => by
    have hS := binom x y n
    -- the x-part
    have hA : sumTo (n + 1) (fun k => C n k * x ^ k * y ^ (n - k)) * x
        = sumTo (n + 1) (fun k => C n k * x ^ (k + 1) * y ^ (n - k)) := by
      rw [sum_mul]
      exact sum_ext _ _ _ (fun k _ => mul_swap3 _ _ _ _)
    -- the y-part
    have hB : sumTo (n + 1) (fun k => C n k * x ^ k * y ^ (n - k)) * y
        = y ^ (n + 1) + sumTo n (fun k => C n (k + 1) * x ^ (k + 1) * y ^ (n - k)) := by
      rw [sum_mul, sum_shift]
      show C n 0 * x ^ 0 * y ^ n * y + _ = _
      rw [C_zero_right, Nat.one_mul, Nat.pow_zero, Nat.one_mul]
      apply congrArg (fun t => y ^ (n + 1) + t)
      apply sum_ext
      intro k hk
      rw [nmul_assoc (C n (k + 1) * x ^ (k + 1))]
      show C n (k + 1) * x ^ (k + 1) * y ^ (n - (k + 1) + 1) = _
      rw [sub_succ_add n k hk]
    -- the target, split
    have hT : sumTo (n + 1 + 1) (fun k => C (n + 1) k * x ^ k * y ^ (n + 1 - k))
        = y ^ (n + 1) + (sumTo (n + 1) (fun k => C n k * x ^ (k + 1) * y ^ (n - k))
            + sumTo n (fun k => C n (k + 1) * x ^ (k + 1) * y ^ (n - k))) := by
      rw [sum_shift]
      show C (n + 1) 0 * x ^ 0 * y ^ (n + 1) + _ = _
      rw [C_zero_right, Nat.one_mul, Nat.pow_zero, Nat.one_mul]
      apply congrArg (fun t => y ^ (n + 1) + t)
      have h1 : sumTo (n + 1) (fun k => C (n + 1) (k + 1) * x ^ (k + 1) * y ^ (n + 1 - (k + 1)))
          = sumTo (n + 1) (fun k => C n k * x ^ (k + 1) * y ^ (n - k)
              + C n (k + 1) * x ^ (k + 1) * y ^ (n - k)) := by
        apply sum_ext
        intro k _
        rw [Nat.succ_sub_succ, C_succ_succ, nright_distrib, nright_distrib]
      rw [h1, sum_add]
      apply congrArg (fun t => sumTo (n + 1) (fun k => C n k * x ^ (k + 1) * y ^ (n - k)) + t)
      show _ + C n (n + 0 + 1) * x ^ (n + 1) * y ^ (n - n) = _
      rw [C_gt n 0, nzero_mul, nzero_mul, Nat.add_zero]
    rw [hT]
    show (x + y) ^ n * (x + y) = _
    rw [hS, nleft_distrib, hA, hB]
    exact nadd_left_comm _ _ _

/-! ## Frobenius -/

theorem sum_mid (p : Nat) (f : Nat → Nat) : ∀ m : Nat,
    (∀ k, 0 < k → k ≤ m → Dv p (f k)) → ∃ q, sumTo (m + 1) f = f 0 + q * p
  | 0, _ => ⟨0, by rw [nzero_mul]; exact nzero_add (f 0)⟩
  | m + 1, h =>
    match sum_mid p f m (fun k h0 hk => h k h0 (Nat.le_succ_of_le hk)),
      h (m + 1) (Nat.zero_lt_succ m) (Nat.le_refl _) with
    | ⟨q, hq⟩, ⟨e, he⟩ =>
      ⟨q + e, by
        show sumTo (m + 1) f + f (m + 1) = _
        rw [hq, he, nright_distrib, nadd_assoc]⟩

theorem rem_add_left (m' a c : Nat) :
    rem (m' + 1) (a + c) = rem (m' + 1) (rem (m' + 1) a + c) :=
  match rem_spec m' a with
  | ⟨q, r, _, ha, _, hr⟩ => by
    rw [hr, ha, nadd_assoc, rem_add_mul]

theorem rem_add_congr (m' a b c : Nat) (h : rem (m' + 1) a = rem (m' + 1) b) :
    rem (m' + 1) (a + c) = rem (m' + 1) (b + c) := by
  rw [rem_add_left m' a c, h, ← rem_add_left m' b c]

theorem frob (p x y : Nat) (hp : Pr p) : rem p ((x + y) ^ p) = rem p (x ^ p + y ^ p) :=
  match hp with
  | ⟨⟨j, hj⟩, _⟩ => by
    have hmid : ∀ k, 0 < k → k ≤ j + 1 →
        Dv p (C p k * x ^ k * y ^ (p - k)) := by
      intro k h0 hk
      apply dv_mul_right
      apply dv_mul_right
      apply prime_dvd_C p k hp h0
      rw [hj]
      exact Nat.lt_succ_of_le hk
    match sum_mid p (fun k => C p k * x ^ k * y ^ (p - k)) (j + 1) hmid with
    | ⟨q, hq⟩ =>
      have hsplit : (x + y) ^ p = y ^ p + q * p + x ^ p := by
        rw [binom x y p]
        have e0 : C p 0 * x ^ 0 * y ^ (p - 0) = y ^ p := by
          rw [C_zero_right, Nat.one_mul, Nat.pow_zero, Nat.one_mul]; rfl
        have ep : C p p * x ^ p * y ^ (p - p) = x ^ p := by
          rw [C_self, Nat.one_mul, Nat.sub_self, Nat.pow_zero, Nat.mul_one]
        have hq' := hq
        rw [e0] at hq'
        show sumTo p (fun k => C p k * x ^ k * y ^ (p - k)) + C p p * x ^ p * y ^ (p - p) = _
        rw [ep]
        have hpj : p = j + 1 + 1 := hj
        rw [hpj] at hq' ⊢
        rw [hq']
      rw [hsplit, nadd_right_comm, nadd_comm (y ^ p + x ^ p) (q * p), nadd_comm (y ^ p) (x ^ p),
        hj, rem_add_mul]

/-! ## Fermat -/

theorem fermat (p : Nat) (hp : Pr p) : ∀ x : Nat, rem p (x ^ p) = rem p x
  | 0 => match hp with
    | ⟨⟨j, hj⟩, _⟩ => by rw [hj]; rfl
  | x + 1 => by
    rw [frob p x 1 hp, Nat.one_pow]
    match hp with
    | ⟨⟨j, hj⟩, _⟩ =>
      rw [hj] at ⊢
      have ih := fermat p hp x
      rw [hj] at ih
      exact rem_add_congr (j + 1) _ _ 1 ih

/-! ## Checks -/

theorem C_values : C 5 2 = 10 ∧ C 7 3 = 35 ∧ C 10 5 = 252 := ⟨rfl, rfl, rfl⟩

end FrobChain

#print axioms FrobChain.C_zero_right
#print axioms FrobChain.C_gt
#print axioms FrobChain.C_self
#print axioms FrobChain.C_one
#print axioms FrobChain.absorb'
#print axioms FrobChain.absorb
#print axioms FrobChain.dv_mul_right
#print axioms FrobChain.prime_dvd_C
#print axioms FrobChain.sum_ext
#print axioms FrobChain.sum_add
#print axioms FrobChain.sum_mul
#print axioms FrobChain.sum_shift
#print axioms FrobChain.sub_succ_add
#print axioms FrobChain.mul_swap3
#print axioms FrobChain.binom
#print axioms FrobChain.sum_mid
#print axioms FrobChain.rem_add_left
#print axioms FrobChain.rem_add_congr
#print axioms FrobChain.frob
#print axioms FrobChain.fermat
#print axioms FrobChain.C_values
