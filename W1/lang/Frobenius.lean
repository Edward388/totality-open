/-
  lang/Frobenius — T43, cycle 2: GL1 over a general number field, the general pieces.

  (a) The reciprocity shell, for any group G and any set of primes P with a Frobenius map
      frob : P → G and a Chebotarev section sec : G → P (frob (sec g) = g):
        shell          λ factors through frob  ↔  λ = λ ∘ sec ∘ frob
        shell_unique   the factor is λ ∘ sec
      Over a number field F with abelian L/F, G = Gal(L/F) and frob p = Artin symbol; the arithmetic
      inputs are the Frobenius map itself and the section (Chebotarev). For non-abelian G the same
      shell applies with frob landing in conjugacy classes.
  (b) Frobenius is additive in characteristic p, in every commutative ring (every residue field
      O_F/p of every number field):
        ev_nxt         ev (nxt p r) = (a + b) · ev r + p • b^|r|   (Pascal rows, no subtraction)
        ev_row         (a + b)^n = ev (row n)                       (binomial theorem)
        C_absorb       (k + 1) C(n+1, k+1) = (n + 1) C(n, k)
        dv_choose      p | C(p, k+1) for k + 1 < p, p prime          (Euclid: FTAChain.euclid_core)
        row_eq         row n = [C(n,0), …, C(n,n)]
        nsm_char       p • 1 = 0  ⇒  (q p) • y = 0
        frob_add       p prime, p • 1 = 0  ⇒  (a + b)^p = a^p + b^p
        pw_mul         (a b)^n = a^n b^n
      So x ↦ x^p is a ring endomorphism of every commutative ring of characteristic p.

  Lean 4 core only, proofs by hand, no axioms.
-/
import W1.DetChain
import W1.FTAChain

namespace Frobenius

/-! ## (a) The shell -/

section Shell
variable {P G R : Type} (frob : P → G) (sec : G → P) (hs : ∀ g, frob (sec g) = g)

theorem shell (lam : P → R) (hs : ∀ g, frob (sec g) = g) :
    (∃ χ : G → R, ∀ p, lam p = χ (frob p)) ↔ ∀ p, lam p = lam (sec (frob p)) :=
  ⟨fun ⟨χ, hχ⟩ p => by rw [hχ p, hχ (sec (frob p)), hs (frob p)],
   fun h => ⟨fun g => lam (sec g), h⟩⟩

theorem shell_unique (lam : P → R) (χ : G → R) (hs : ∀ g, frob (sec g) = g)
    (hχ : ∀ p, lam p = χ (frob p)) (g : G) : χ g = lam (sec g) := by
  rw [hχ (sec g), hs g]

end Shell

/-! ## (b) Pascal rows and the binomial theorem in a commutative ring -/

section Binom
variable {R : Type} (K : DetChain.CRing R)

/-- `n • x`. -/
def nsm : Nat → R → R
  | 0, _ => K.zero
  | n + 1, x => K.add (nsm n x) x

def pw (x : R) : Nat → R
  | 0 => K.one
  | k + 1 => K.mul (pw x k) x

/-- Homogeneous evaluation of a coefficient list `c_0, …, c_d`: `Σ c_k a^k b^(d-k)`. -/
def ev (a b : R) : List Nat → R
  | [] => K.zero
  | c :: cs => K.add (nsm K c (pw K b cs.length)) (K.mul a (ev a b cs))

/-- Next Pascal row: `n_k = r_k + r_(k-1)`. -/
def nxt : Nat → List Nat → List Nat
  | p, [] => [p]
  | p, c :: cs => (c + p) :: nxt c cs

def row : Nat → List Nat
  | 0 => [1]
  | n + 1 => nxt 0 (row n)

theorem nsm_add (m n : Nat) (x : R) : nsm K (m + n) x = K.add (nsm K m x) (nsm K n x) := by
  induction n with
  | zero => exact (DetChain.add_zero' K _).symm
  | succ n ih =>
    show K.add (nsm K (m + n) x) x = K.add (nsm K m x) (K.add (nsm K n x) x)
    rw [ih, K.add_assoc]

theorem mul_nsm (a : R) (n : Nat) (x : R) : K.mul a (nsm K n x) = nsm K n (K.mul a x) := by
  induction n with
  | zero => exact DetChain.mul_zero K a
  | succ n ih =>
    show K.mul a (K.add (nsm K n x) x) = K.add (nsm K n (K.mul a x)) (K.mul a x)
    rw [K.distrib, ih]

theorem len_nxt : ∀ (p : Nat) (r : List Nat), (nxt p r).length = r.length + 1
  | _, [] => rfl
  | _, c :: cs => congrArg Nat.succ (len_nxt c cs)

theorem add4 (u v w z : R) : K.add (K.add u v) (K.add w z) = K.add (K.add u w) (K.add v z) :=
  DetChain.add_mid4 K u v w z

theorem nsm_eq_mul (n : Nat) (x : R) : nsm K n x = K.mul (nsm K n K.one) x := by
  induction n with
  | zero => exact (DetChain.zero_mul' K x).symm
  | succ n ih =>
    show K.add (nsm K n x) x = K.mul (K.add (nsm K n K.one) K.one) x
    rw [ih, DetChain.right_distrib, K.one_mul]

theorem perm4 (X Y Z U : R) : K.add (K.add X Y) (K.add Z U) = K.add (K.add (K.add U X) Z) Y := by
  rw [K.add_comm Z U, add4 K, K.add_comm X U, K.add_assoc (K.add U X) Z Y, K.add_comm Z Y,
    ← K.add_assoc (K.add U X) Y Z, K.add_assoc U X Y, K.add_comm (K.add U (K.add X Y)) Z,
    K.add_comm Z, K.add_assoc U (K.add X Y) Z, K.add_comm (K.add X Y) Z, ← K.add_assoc U Z]

theorem swap3' (a s E : R) : K.mul a (K.mul s E) = K.mul s (K.mul a E) := by
  rw [← K.mul_assoc, K.mul_comm a s, K.mul_assoc]

theorem ring_step (a b C P E B : R) :
    K.add (K.add (K.mul C (K.mul B b)) (K.mul P (K.mul B b))) (K.mul a (K.add (K.mul (K.add a b) E) (K.mul C B)))
      = K.add (K.mul (K.add a b) (K.add (K.mul C B) (K.mul a E))) (K.mul P (K.mul B b)) := by
  have l1 : K.mul a (K.add (K.mul (K.add a b) E) (K.mul C B))
      = K.add (K.mul (K.add a b) (K.mul a E)) (K.mul a (K.mul C B)) := by
    rw [K.distrib, swap3' K a (K.add a b) E]
  have r1 : K.mul (K.add a b) (K.add (K.mul C B) (K.mul a E))
      = K.add (K.add (K.mul a (K.mul C B)) (K.mul C (K.mul B b))) (K.mul (K.add a b) (K.mul a E)) := by
    rw [K.distrib, DetChain.right_distrib, K.mul_comm b (K.mul C B), K.mul_assoc C B b]
  rw [l1, r1]
  exact perm4 K _ _ _ _

/-- **Pascal step**: `ev (nxt p r) = (a + b) · ev r + p • b^|r|`. -/
theorem ev_nxt (a b : R) : ∀ (p : Nat) (r : List Nat),
    ev K a b (nxt p r) = K.add (K.mul (K.add a b) (ev K a b r)) (nsm K p (pw K b r.length))
  | p, [] => by
    show K.add (nsm K p (pw K b 0)) (K.mul a K.zero) = K.add (K.mul (K.add a b) K.zero) (nsm K p (pw K b 0))
    rw [DetChain.mul_zero, DetChain.mul_zero, DetChain.add_zero', K.zero_add]
  | p, c :: cs => by
    show K.add (nsm K (c + p) (pw K b (nxt c cs).length)) (K.mul a (ev K a b (nxt c cs)))
      = K.add (K.mul (K.add a b) (K.add (nsm K c (pw K b cs.length)) (K.mul a (ev K a b cs))))
          (nsm K p (pw K b (cs.length + 1)))
    rw [ev_nxt a b c cs, len_nxt, nsm_add]
    have hB' : pw K b (cs.length + 1) = K.mul (pw K b cs.length) b := rfl
    rw [hB', nsm_eq_mul K c (K.mul (pw K b cs.length) b), nsm_eq_mul K p (K.mul (pw K b cs.length) b),
      nsm_eq_mul K c (pw K b cs.length)]
    exact ring_step K a b _ _ _ _

theorem ev_row (a b : R) : ∀ n, ev K a b (row n) = pw K (K.add a b) n
  | 0 => by
    show K.add (nsm K 1 (pw K b 0)) (K.mul a K.zero) = K.one
    rw [DetChain.mul_zero, DetChain.add_zero']
    show K.add K.zero K.one = K.one
    exact K.zero_add _
  | n + 1 => by
    show ev K a b (nxt 0 (row n)) = K.mul (pw K (K.add a b) n) (K.add a b)
    rw [ev_nxt, ev_row a b n]
    show K.add (K.mul (K.add a b) (pw K (K.add a b) n)) K.zero = _
    rw [DetChain.add_zero', K.mul_comm]

end Binom

/-! ## Binomial coefficients, and p | C(p, k) -/

section Choose
open FTAChain

def C : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => C n k + C n (k + 1)

theorem C_zero_right : ∀ n, C n 0 = 1
  | 0 => rfl
  | _ + 1 => rfl

theorem C_above : ∀ n k, C n (k + n + 1) = 0
  | 0, _ => rfl
  | n + 1, k => by
    show C n (k + n + 1) + C n (k + n + 1 + 1) = 0
    have e : k + n + 1 + 1 = (k + 1) + n + 1 := by rw [nadd_right_comm k n 1]
    rw [C_above n k, e, C_above n (k + 1)]

theorem C_above' (n : Nat) : C n (n + 1) = 0 := by
  have h := C_above n 0
  rw [nzero_add] at h
  exact h

theorem C_self : ∀ n, C n n = 1
  | 0 => rfl
  | n + 1 => by
    show C n n + C n (n + 1) = 1
    rw [C_self n, C_above' n]

theorem C_one : ∀ n, C (n + 1) 1 = n + 1
  | 0 => rfl
  | n + 1 => by
    show C (n + 1) 0 + C (n + 1) 1 = n + 1 + 1
    rw [C_zero_right, C_one n, nadd_comm]

/-- `(k + 1) · C(n+1, k+1) = (n + 1) · C(n, k)`. -/
theorem C_absorb : ∀ n k, (k + 1) * C (n + 1) (k + 1) = (n + 1) * C n k
  | 0, 0 => rfl
  | 0, k + 1 => by
    show (k + 1 + 1) * (C 0 (k + 1) + C 0 (k + 1 + 1)) = 1 * C 0 (k + 1)
    rfl
  | n + 1, 0 => by
    show 1 * (C (n + 1) 0 + C (n + 1) 1) = (n + 1 + 1) * C (n + 1) 0
    rw [C_zero_right, C_one, nmul_one (n + 1 + 1), nmul_comm 1, nmul_one, nadd_comm]
  | n + 1, j + 1 => by
    show (j + 1 + 1) * (C (n + 1) (j + 1) + C (n + 1) (j + 1 + 1)) = (n + 1 + 1) * C (n + 1) (j + 1)
    rw [nleft_distrib, C_absorb n (j + 1)]
    have e1 : (j + 1 + 1) * C (n + 1) (j + 1) = (n + 1) * C n j + C (n + 1) (j + 1) := by
      rw [nsucc_mul, C_absorb n j]
    rw [e1]
    show (n + 1) * C n j + C (n + 1) (j + 1) + (n + 1) * C n (j + 1) = (n + 1 + 1) * (C n j + C n (j + 1))
    rw [nsucc_mul (n + 1), nleft_distrib (n + 1), nadd_right_comm]
    rfl

theorem le_succ_self_absurd : ∀ n, Le (n + 1) n → False
  | 0, h => le_zero_absurd 0 h
  | n + 1, h => le_succ_self_absurd n (le_pred (n + 1) n h)

/-- **p divides C(p, k+1) for k + 1 < p** (p = j + 2 prime). -/
theorem dv_choose (j k : Nat) (hpr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1)
    (hk : Le (k + 1 + 1) (j + 1 + 1)) : Dv (j + 1 + 1) (C (j + 1 + 1) (k + 1)) := by
  have h1 : Dv (j + 1 + 1) ((k + 1) * C (j + 1 + 1) (k + 1)) :=
    ⟨C (j + 1) k, by rw [C_absorb (j + 1) k, nmul_comm]⟩
  cases euclid_core j k (C (j + 1 + 1) (k + 1)) hpr h1 with
  | inl h => exact absurd (le_trans' _ _ _ hk (dv_le (j + 1 + 1) k h)) (le_succ_self_absurd (k + 1))
  | inr h => exact h

/-- `[C n k, C n (k+1), …]`, `m` entries. -/
def listC (n : Nat) : Nat → Nat → List Nat
  | _, 0 => []
  | k, m + 1 => C n k :: listC n (k + 1) m

theorem nxt_listC (n : Nat) : ∀ (m k : Nat), C n (k + 1 + m) = 0 →
    nxt (C n k) (listC n (k + 1) m) = listC (n + 1) (k + 1) (m + 1)
  | 0, k, h => by
    show [C n k] = [C n k + C n (k + 1)]
    rw [show C n (k + 1) = 0 from h]
    exact rfl
  | m + 1, k, h => by
    show (C n (k + 1) + C n k) :: nxt (C n (k + 1)) (listC n (k + 1 + 1) m)
      = (C n k + C n (k + 1)) :: listC (n + 1) (k + 1 + 1) (m + 1)
    have h' : C n (k + 1 + 1 + m) = 0 := by
      rw [nadd_assoc (k + 1) 1 m, nadd_comm 1 m]; exact h
    rw [nxt_listC n m (k + 1) h', nadd_comm (C n (k + 1))]

theorem row_eq : ∀ n, row n = listC n 0 (n + 1)
  | 0 => rfl
  | n + 1 => by
    show nxt 0 (row n) = C (n + 1) 0 :: listC (n + 1) 1 (n + 1)
    rw [row_eq n]
    show (C n 0 + 0) :: nxt (C n 0) (listC n 1 n) = C (n + 1) 0 :: listC (n + 1) 1 (n + 1)
    have h : C n (0 + 1 + n) = 0 := by rw [nadd_comm (0 + 1) n]; exact C_above' n
    rw [nxt_listC n n 0 h, C_zero_right n, C_zero_right (n + 1)]

end Choose

/-! ## Frobenius in characteristic p -/

section Frob
open FTAChain
variable {R : Type} (K : DetChain.CRing R)

theorem len_listC (n : Nat) : ∀ k m, (listC n k m).length = m
  | _, 0 => rfl
  | k, m + 1 => congrArg Nat.succ (len_listC n (k + 1) m)

theorem nsm_one (x : R) : nsm K 1 x = x := K.zero_add x

theorem nsm_mul_nat (q : Nat) (x : R) : ∀ n, nsm K (q * n) x = nsm K n (nsm K q x)
  | 0 => rfl
  | n + 1 => by
    show nsm K (q * n + q) x = K.add (nsm K n (nsm K q x)) (nsm K q x)
    rw [nsm_add, nsm_mul_nat q x n]

/-- In characteristic `p` (p • 1 = 0) every multiple of `p` kills every element. -/
theorem nsm_char (p q : Nat) (hp : nsm K p K.one = K.zero) (y : R) : nsm K (q * p) y = K.zero := by
  rw [nsm_mul_nat, nsm_eq_mul, hp, DetChain.zero_mul']

theorem ev_tail (a b : R) (n : Nat) : ∀ m k, (∀ i y, Le (i + 1) m → nsm K (C n (k + i)) y = K.zero) →
    ev K a b (listC n k (m + 1)) = K.mul (pw K a m) (nsm K (C n (k + m)) K.one)
  | 0, k, _ => by
    show K.add (nsm K (C n k) K.one) (K.mul a K.zero) = K.mul K.one (nsm K (C n k) K.one)
    rw [DetChain.mul_zero, DetChain.add_zero', K.one_mul]
  | m + 1, k, h => by
    show K.add (nsm K (C n k) (pw K b (listC n (k + 1) (m + 1)).length)) (K.mul a (ev K a b (listC n (k + 1) (m + 1))))
      = K.mul (K.mul (pw K a m) a) (nsm K (C n (k + (m + 1))) K.one)
    have h0 : nsm K (C n k) (pw K b (listC n (k + 1) (m + 1)).length) = K.zero :=
      h 0 _ ⟨m, nadd_comm 1 m⟩
    have h' : ∀ i y, Le (i + 1) m → nsm K (C n (k + 1 + i)) y = K.zero := fun i y hi => by
      rw [nadd_assoc k 1 i, nadd_comm 1 i]
      exact h (i + 1) y (le_succ (i + 1) m hi)
    rw [h0, K.zero_add, ev_tail a b n m (k + 1) h', ← K.mul_assoc, K.mul_comm a (pw K a m),
      nadd_assoc k 1 m, nadd_comm 1 m]

/-- **Frobenius is additive in characteristic p** (p = j + 2 prime, p • 1 = 0 in the ring):
    `(a + b)^p = a^p + b^p`. This holds in every residue ring `O_F/p` of every number field. -/
theorem frob_add (j : Nat) (hpr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1)
    (hp : nsm K (j + 1 + 1) K.one = K.zero) (a b : R) :
    pw K (K.add a b) (j + 1 + 1) = K.add (pw K a (j + 1 + 1)) (pw K b (j + 1 + 1)) := by
  rw [← ev_row K a b, row_eq]
  show K.add (nsm K (C (j + 1 + 1) 0) (pw K b (listC (j + 1 + 1) 1 (j + 1 + 1)).length))
      (K.mul a (ev K a b (listC (j + 1 + 1) 1 (j + 1 + 1)))) = _
  have hv : ∀ i y, Le (i + 1) (j + 1) → nsm K (C (j + 1 + 1) (1 + i)) y = K.zero := fun i y hi => by
    rw [nadd_comm 1 i]
    obtain ⟨q, hq⟩ := dv_choose j i hpr (le_succ (i + 1) (j + 1) hi)
    rw [hq]
    exact nsm_char K (j + 1 + 1) q hp y
  rw [ev_tail K a b (j + 1 + 1) (j + 1) 1 hv, len_listC, C_zero_right, nsm_one]
  have hc : C (j + 1 + 1) (1 + (j + 1)) = 1 := by rw [nadd_comm 1 (j + 1)]; exact C_self (j + 1 + 1)
  rw [hc, nsm_one, ← K.mul_assoc, K.mul_comm a (pw K a (j + 1)), K.add_comm]
  show K.add (K.mul (K.mul (pw K a (j + 1)) a) K.one) (pw K b (j + 1 + 1)) = _
  rw [K.mul_comm _ K.one, K.one_mul]
  rfl

theorem pw_mul (a b : R) : ∀ n, pw K (K.mul a b) n = K.mul (pw K a n) (pw K b n)
  | 0 => (K.one_mul K.one).symm
  | n + 1 => by
    show K.mul (pw K (K.mul a b) n) (K.mul a b) = K.mul (K.mul (pw K a n) a) (K.mul (pw K b n) b)
    rw [pw_mul a b n, K.mul_assoc, ← K.mul_assoc (pw K b n) a b, K.mul_comm (pw K b n) a,
      K.mul_assoc a (pw K b n) b, ← K.mul_assoc (pw K a n) a]

end Frob

end Frobenius

#print axioms Frobenius.shell
#print axioms Frobenius.shell_unique
#print axioms Frobenius.nsm_add
#print axioms Frobenius.mul_nsm
#print axioms Frobenius.len_nxt
#print axioms Frobenius.add4
#print axioms Frobenius.nsm_eq_mul
#print axioms Frobenius.perm4
#print axioms Frobenius.swap3'
#print axioms Frobenius.ring_step
#print axioms Frobenius.ev_nxt
#print axioms Frobenius.ev_row
#print axioms Frobenius.C_zero_right
#print axioms Frobenius.C_above
#print axioms Frobenius.C_above'
#print axioms Frobenius.C_self
#print axioms Frobenius.C_one
#print axioms Frobenius.C_absorb
#print axioms Frobenius.le_succ_self_absurd
#print axioms Frobenius.dv_choose
#print axioms Frobenius.nxt_listC
#print axioms Frobenius.row_eq
#print axioms Frobenius.len_listC
#print axioms Frobenius.nsm_one
#print axioms Frobenius.nsm_mul_nat
#print axioms Frobenius.nsm_char
#print axioms Frobenius.ev_tail
#print axioms Frobenius.frob_add
#print axioms Frobenius.pw_mul
