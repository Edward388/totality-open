/-
  lang/GLnLocal — T43, cycle 6 (GL_n at an unramified place, every n).

  Satake / Frobenius data α = (α_1, …, α_n) (a list in any commutative ring).
    cf α     coefficients of Π (1 − α_i X)        (cf (a :: α) (k+1) = cf α (k+1) − a · cf α k)
    hk α     complete homogeneous h_k(α)          (hk (a :: α) (k+1) = hk α (k+1) + a · hk (a :: α) k)
             = tr Sym^k of diag(α) = the Hecke eigenvalue of T_(p^k) for GL_n
    conv     Cauchy product of sequences, by conv c h (k+1) = c 0 · h (k+1) + conv (c ∘ succ) h k
  Proved:
    conv_cf_hk     conv (cf α) (hk α) = δ_0, i.e.  Σ_k h_k X^k = 1 / Π (1 − α_i X)  (the local L-factor)
    conv_unique    if c 0 = 1, the sequence h with conv c h = δ_0 is unique
  So at an unramified p the Hecke eigen-system (a(p^k))_k and the Satake polynomial Π (1 − α_i X)
  determine each other (place = solve conv c h = δ, read = the polynomial), for every n.

  Lean 4 core only, proofs by hand, no axioms.
-/
import W1.DetChain

namespace GLnLocal

variable {R : Type} (K : DetChain.CRing R)

def cf : List R → Nat → R
  | [], 0 => K.one
  | [], _ + 1 => K.zero
  | _ :: α, 0 => cf α 0
  | a :: α, k + 1 => K.add (cf α (k + 1)) (K.neg (K.mul a (cf α k)))

/-- One more variable: `hkc a H 0 = H 0`, `hkc a H (k+1) = H (k+1) + a · hkc a H k`. -/
def hkc (a : R) (H : Nat → R) : Nat → R
  | 0 => H 0
  | k + 1 => K.add (H (k + 1)) (K.mul a (hkc a H k))

def hk : List R → Nat → R
  | [] => fun k => match k with
    | 0 => K.one
    | _ + 1 => K.zero
  | a :: α => hkc K a (hk α)

/-- Cauchy product. -/
def conv : (Nat → R) → (Nat → R) → Nat → R
  | c, h, 0 => K.mul (c 0) (h 0)
  | c, h, k + 1 => K.add (K.mul (c 0) (h (k + 1))) (conv (fun i => c (i + 1)) h k)

/-- Shift right: `(sR h) 0 = 0`, `(sR h) (k+1) = h k`. -/
def sR (h : Nat → R) : Nat → R
  | 0 => K.zero
  | k + 1 => h k

def delta : Nat → R
  | 0 => K.one
  | _ + 1 => K.zero

theorem conv_ext (c h g : Nat → R) (hg : ∀ i, h i = g i) : ∀ k, conv K c h k = conv K c g k := by
  intro k
  induction k generalizing c with
  | zero => show K.mul (c 0) (h 0) = K.mul (c 0) (g 0); rw [hg 0]
  | succ k ih =>
    show K.add (K.mul (c 0) (h (k + 1))) (conv K (fun i => c (i + 1)) h k)
      = K.add (K.mul (c 0) (g (k + 1))) (conv K (fun i => c (i + 1)) g k)
    rw [hg (k + 1), ih]

theorem conv_ext_left (c d h : Nat → R) (hcd : ∀ i, c i = d i) : ∀ k, conv K c h k = conv K d h k := by
  intro k
  induction k generalizing c d with
  | zero => show K.mul (c 0) (h 0) = K.mul (d 0) (h 0); rw [hcd 0]
  | succ k ih =>
    show K.add (K.mul (c 0) (h (k + 1))) (conv K (fun i => c (i + 1)) h k)
      = K.add (K.mul (d 0) (h (k + 1))) (conv K (fun i => d (i + 1)) h k)
    rw [hcd 0, ih (fun i => c (i + 1)) (fun i => d (i + 1)) (fun i => hcd (i + 1))]

theorem conv_add (c h g : Nat → R) : ∀ k, conv K c (fun i => K.add (h i) (g i)) k = K.add (conv K c h k) (conv K c g k) := by
  intro k
  induction k generalizing c with
  | zero => exact K.distrib _ _ _
  | succ k ih =>
    show K.add (K.mul (c 0) (K.add (h (k + 1)) (g (k + 1)))) (conv K (fun i => c (i + 1)) (fun i => K.add (h i) (g i)) k)
      = K.add (K.add (K.mul (c 0) (h (k + 1))) (conv K (fun i => c (i + 1)) h k))
          (K.add (K.mul (c 0) (g (k + 1))) (conv K (fun i => c (i + 1)) g k))
    rw [ih, K.distrib, DetChain.add_mid4]

theorem conv_add_left (c d h : Nat → R) : ∀ k, conv K (fun i => K.add (c i) (d i)) h k = K.add (conv K c h k) (conv K d h k) := by
  intro k
  induction k generalizing c d with
  | zero => exact DetChain.right_distrib K _ _ _
  | succ k ih =>
    show K.add (K.mul (K.add (c 0) (d 0)) (h (k + 1))) (conv K (fun i => K.add (c (i + 1)) (d (i + 1))) h k)
      = K.add (K.add (K.mul (c 0) (h (k + 1))) (conv K (fun i => c (i + 1)) h k))
          (K.add (K.mul (d 0) (h (k + 1))) (conv K (fun i => d (i + 1)) h k))
    rw [ih (fun i => c (i + 1)) (fun i => d (i + 1)), DetChain.right_distrib, DetChain.add_mid4]

theorem conv_smul_left (c h : Nat → R) (a : R) : ∀ k, conv K (fun i => K.mul a (c i)) h k = K.mul a (conv K c h k) := by
  intro k
  induction k generalizing c with
  | zero => show K.mul (K.mul a (c 0)) (h 0) = K.mul a (K.mul (c 0) (h 0)); exact K.mul_assoc _ _ _
  | succ k ih =>
    show K.add (K.mul (K.mul a (c 0)) (h (k + 1))) (conv K (fun i => K.mul a (c (i + 1))) h k)
      = K.mul a (K.add (K.mul (c 0) (h (k + 1))) (conv K (fun i => c (i + 1)) h k))
    rw [ih (fun i => c (i + 1)), K.distrib, K.mul_assoc]

theorem conv_smul (c h : Nat → R) (a : R) : ∀ k, conv K c (fun i => K.mul a (h i)) k = K.mul a (conv K c h k) := by
  intro k
  induction k generalizing c with
  | zero =>
    show K.mul (c 0) (K.mul a (h 0)) = K.mul a (K.mul (c 0) (h 0))
    rw [← K.mul_assoc, K.mul_comm (c 0) a, K.mul_assoc]
  | succ k ih =>
    show K.add (K.mul (c 0) (K.mul a (h (k + 1)))) (conv K (fun i => c (i + 1)) (fun i => K.mul a (h i)) k)
      = K.mul a (K.add (K.mul (c 0) (h (k + 1))) (conv K (fun i => c (i + 1)) h k))
    rw [ih, K.distrib, ← K.mul_assoc, K.mul_comm (c 0) a, K.mul_assoc]

theorem conv_zero_left (c h : Nat → R) (hc : ∀ i, c i = K.zero) : ∀ k, conv K c h k = K.zero := by
  intro k
  induction k generalizing c with
  | zero => show K.mul (c 0) (h 0) = K.zero; rw [hc 0, DetChain.zero_mul']
  | succ k ih =>
    show K.add (K.mul (c 0) (h (k + 1))) (conv K (fun i => c (i + 1)) h k) = K.zero
    rw [hc 0, DetChain.zero_mul', ih (fun i => c (i + 1)) (fun i => hc (i + 1)), K.zero_add]

theorem conv_sR_right (c h : Nat → R) : ∀ k, conv K c (sR K h) (k + 1) = conv K c h k := by
  intro k
  induction k generalizing c with
  | zero =>
    show K.add (K.mul (c 0) (h 0)) (K.mul (c 1) K.zero) = K.mul (c 0) (h 0)
    rw [DetChain.mul_zero, DetChain.add_zero']
  | succ k ih =>
    show K.add (K.mul (c 0) (h (k + 1))) (conv K (fun i => c (i + 1)) (sR K h) (k + 1))
      = K.add (K.mul (c 0) (h (k + 1))) (conv K (fun i => c (i + 1)) h k)
    rw [ih]

theorem conv_sR_right0 (c h : Nat → R) : conv K c (sR K h) 0 = K.zero := DetChain.mul_zero K _

/-- `conv c (sR h) = sR (conv c h)` pointwise. -/
theorem conv_sR (c h : Nat → R) : ∀ k, conv K c (sR K h) k = sR K (conv K c h) k
  | 0 => conv_sR_right0 K c h
  | k + 1 => conv_sR_right K c h k

theorem cf_cons (a : R) (α : List R) (k : Nat) :
    cf K (a :: α) k = K.add (cf K α k) (K.neg (K.mul a (sR K (cf K α) k))) := by
  cases k with
  | zero =>
    show cf K α 0 = K.add (cf K α 0) (K.neg (K.mul a K.zero))
    rw [DetChain.mul_zero]
    have : K.neg K.zero = K.zero := (DetChain.neg_unique K _ _ (K.zero_add K.zero)).symm
    rw [this, DetChain.add_zero']
  | succ k => rfl

theorem hk_cons (a : R) (α : List R) (k : Nat) :
    hk K (a :: α) k = K.add (hk K α k) (K.mul a (sR K (hk K (a :: α)) k)) := by
  cases k with
  | zero =>
    show hk K α 0 = K.add (hk K α 0) (K.mul a K.zero)
    rw [DetChain.mul_zero, DetChain.add_zero']
  | succ k => rfl

theorem neg_as_mul (x : R) : K.neg x = K.mul (K.neg K.one) x := by
  rw [DetChain.neg_mul_left, K.one_mul]

/-- **The local L-factor**: `Σ h_k(α) X^k · Π (1 − α_i X) = 1`. -/
theorem conv_cf_hk : ∀ (α : List R) (k : Nat), conv K (cf K α) (hk K α) k = delta K k
  | [], 0 => K.one_mul K.one
  | [], k + 1 => by
    show K.add (K.mul K.one K.zero) (conv K (fun i => cf K [] (i + 1)) (hk K []) k) = K.zero
    rw [DetChain.mul_zero, K.zero_add]
    exact conv_zero_left K _ _ (fun i => rfl) k
  | a :: α, k => by
    -- D = conv (cf α) (hk (a::α)) satisfies D = δ + a sR D
    have hD : ∀ j, conv K (cf K α) (hk K (a :: α)) j
        = K.add (delta K j) (K.mul a (sR K (conv K (cf K α) (hk K (a :: α))) j)) := fun j => by
      rw [conv_ext K _ _ _ (hk_cons K a α) j, conv_add, conv_smul, conv_cf_hk α j, conv_sR]
    -- conv (cf (a::α)) H' = D − a sR D
    rw [conv_ext_left K _ _ _ (cf_cons K a α) k, conv_add_left,
      conv_ext_left K (fun i => K.neg (K.mul a (sR K (cf K α) i))) (fun i => K.mul (K.neg a) (sR K (cf K α) i)) _
        (fun i => by rw [neg_as_mul K, ← K.mul_assoc, ← neg_as_mul K]) k,
      conv_smul_left]
    -- conv (sR c) h = sR (conv c h)
    have hsl : ∀ j, conv K (sR K (cf K α)) (hk K (a :: α)) j = sR K (conv K (cf K α) (hk K (a :: α))) j := by
      intro j
      cases j with
      | zero => show K.mul K.zero _ = K.zero; exact DetChain.zero_mul' K _
      | succ j =>
        show K.add (K.mul K.zero _) (conv K (fun i => sR K (cf K α) (i + 1)) (hk K (a :: α)) j) = _
        rw [DetChain.zero_mul', K.zero_add]
        exact conv_ext_left K _ _ _ (fun i => rfl) j
    rw [hsl k, hD k, K.add_assoc, DetChain.neg_mul_left K a, K.add_neg, DetChain.add_zero']

/-- `conv d h m` depends only on `h 0, …, h m`. -/
theorem conv_dep (d h g : Nat → R) : ∀ m, (∀ j, j ≤ m → h j = g j) → conv K d h m = conv K d g m := by
  intro m
  induction m generalizing d with
  | zero => intro hj; show K.mul (d 0) (h 0) = K.mul (d 0) (g 0); rw [hj 0 (Nat.le_refl 0)]
  | succ m ih =>
    intro hj
    show K.add (K.mul (d 0) (h (m + 1))) (conv K (fun i => d (i + 1)) h m)
      = K.add (K.mul (d 0) (g (m + 1))) (conv K (fun i => d (i + 1)) g m)
    rw [hj (m + 1) (Nat.le_refl _), ih (fun i => d (i + 1)) (fun j hjm => hj j (Nat.le_succ_of_le hjm))]

/-- **Uniqueness**: with `c 0 = 1`, `conv c h = δ` determines `h`. -/
theorem conv_unique (c h g : Nat → R) (hc : c 0 = K.one)
    (hh : ∀ k, conv K c h k = delta K k) (hg : ∀ k, conv K c g k = delta K k) : ∀ k, ∀ j, j ≤ k → h j = g j := by
  intro k
  induction k with
  | zero =>
    intro j hj
    have hj0 : j = 0 := Nat.le_zero.mp hj
    rw [hj0]
    have e := (hh 0).trans (hg 0).symm
    show h 0 = g 0
    have e' : K.mul (c 0) (h 0) = K.mul (c 0) (g 0) := e
    rw [hc, K.one_mul, K.one_mul] at e'
    exact e'
  | succ k ih =>
    intro j hj
    cases Nat.lt_or_eq_of_le hj with
    | inl hlt => exact ih j (Nat.le_of_lt_succ hlt)
    | inr heq =>
      rw [heq]
      have e := (hh (k + 1)).trans (hg (k + 1)).symm
      have e' : K.add (K.mul (c 0) (h (k + 1))) (conv K (fun i => c (i + 1)) h k)
          = K.add (K.mul (c 0) (g (k + 1))) (conv K (fun i => c (i + 1)) g k) := e
      rw [conv_dep K _ h g k ih, hc, K.one_mul, K.one_mul] at e'
      have := congrArg (fun t => K.add t (K.neg (conv K (fun i => c (i + 1)) g k))) e'
      show h (k + 1) = g (k + 1)
      have t1 : K.add (K.add (h (k + 1)) (conv K (fun i => c (i + 1)) g k)) (K.neg (conv K (fun i => c (i + 1)) g k))
          = K.add (K.add (g (k + 1)) (conv K (fun i => c (i + 1)) g k)) (K.neg (conv K (fun i => c (i + 1)) g k)) := this
      rw [K.add_assoc, K.add_neg, DetChain.add_zero', K.add_assoc, K.add_neg, DetChain.add_zero'] at t1
      exact t1

end GLnLocal

#print axioms GLnLocal.conv_ext
#print axioms GLnLocal.conv_ext_left
#print axioms GLnLocal.conv_add
#print axioms GLnLocal.conv_add_left
#print axioms GLnLocal.conv_smul_left
#print axioms GLnLocal.conv_smul
#print axioms GLnLocal.conv_zero_left
#print axioms GLnLocal.conv_sR_right
#print axioms GLnLocal.conv_sR_right0
#print axioms GLnLocal.conv_sR
#print axioms GLnLocal.cf_cons
#print axioms GLnLocal.hk_cons
#print axioms GLnLocal.neg_as_mul
#print axioms GLnLocal.conv_cf_hk
#print axioms GLnLocal.conv_dep
#print axioms GLnLocal.conv_unique
