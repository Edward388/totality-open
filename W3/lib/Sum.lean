/-
  lib/Sum.lean — T46 shared library, cycle 6: finite sums over lists.

  The three trees have separate sumK / lsum / sumL / sumR / sumN, and the same lemmas (append 5 copies, map 4, ext 3, swap 4)
  are proved again each time. Here once, over a commutative semiring (LibSemi.CSemi, Nat included):

    sum K f l           = f l₀ + (f l₁ + (… + 0))   (the same definition as YMChain.sumK: usable directly with `exact`)
    sum_append, sum_map, sum_ext, sum_ext_mem, sum_add, mul_sum, sum_mul, sum_zero, sum_swap,
    sum_mul_sum (product = double sum), sum_const, sum_rng_succ (Σ_{i<n+1} = Σ_{i<n} + f n), sum_rng_add (splitting a range),
    sum_filter (splitting in two by a condition), sum_bij (if l' = l.map σ then Σ_{l'} f = Σ_l f∘σ),
    sum_le (in an ordered semiring, termwise ≤ ⇒ sum ≤; the Le structure below).
  For commutative rings (DetChain.CRing) the same theorems through toSemi K, plus sum_neg, sum_sub, telescope
  (Σ_{i<n} (f(i+1) − f i) = f n − f 0).

  Lean 4 core, hand proofs, no axioms.
-/
import W3.lib.Semi
import W3.lib.RingTac

namespace LibSum
open LibSemi

section Semi
variable {R : Type} (K : CSemi R)

def sum {A : Type} (f : A → R) : List A → R
  | [] => K.zero
  | a :: as => K.add (f a) (sum f as)

/-- 0, 1, …, n−1. -/
def rng : Nat → List Nat
  | 0 => []
  | n + 1 => rng n ++ [n]

theorem sum_nil {A : Type} (f : A → R) : sum K f [] = K.zero := rfl
theorem sum_cons {A : Type} (f : A → R) (a : A) (l : List A) : sum K f (a :: l) = K.add (f a) (sum K f l) := rfl

theorem sum_append {A : Type} (f : A → R) : ∀ l m : List A, sum K f (l ++ m) = K.add (sum K f l) (sum K f m)
  | [], m => (K.zero_add _).symm
  | a :: l, m => by
    show K.add (f a) (sum K f (l ++ m)) = K.add (K.add (f a) (sum K f l)) (sum K f m)
    rw [sum_append f l m, K.add_assoc]

theorem sum_map {A B : Type} (f : B → R) (g : A → B) : ∀ l : List A, sum K f (l.map g) = sum K (fun a => f (g a)) l
  | [] => rfl
  | a :: l => by
    show K.add (f (g a)) (sum K f (l.map g)) = K.add (f (g a)) (sum K (fun a => f (g a)) l)
    rw [sum_map f g l]

theorem sum_ext {A : Type} (f g : A → R) (h : ∀ a, f a = g a) : ∀ l, sum K f l = sum K g l
  | [] => rfl
  | a :: l => by
    show K.add (f a) (sum K f l) = K.add (g a) (sum K g l)
    rw [h a, sum_ext f g h l]

theorem sum_ext_mem {A : Type} (f g : A → R) : ∀ l : List A, (∀ a, a ∈ l → f a = g a) → sum K f l = sum K g l
  | [], _ => rfl
  | a :: l, h => by
    show K.add (f a) (sum K f l) = K.add (g a) (sum K g l)
    rw [h a (List.Mem.head l), sum_ext_mem f g l (fun b hb => h b (List.Mem.tail a hb))]

theorem add_mid4 (a b c d : R) : K.add (K.add a b) (K.add c d) = K.add (K.add a c) (K.add b d) := by
  rw [K.add_assoc, ← K.add_assoc b c d, K.add_comm b c, K.add_assoc c b d, ← K.add_assoc]

theorem sum_add {A : Type} (f g : A → R) :
    ∀ l, sum K (fun a => K.add (f a) (g a)) l = K.add (sum K f l) (sum K g l)
  | [] => (K.zero_add _).symm
  | a :: l => by
    show K.add (K.add (f a) (g a)) (sum K (fun a => K.add (f a) (g a)) l)
      = K.add (K.add (f a) (sum K f l)) (K.add (g a) (sum K g l))
    rw [sum_add f g l, add_mid4]

theorem sum_zero {A : Type} : ∀ l : List A, sum K (fun _ => K.zero) l = K.zero
  | [] => rfl
  | _ :: l => by
    show K.add K.zero (sum K (fun _ => K.zero) l) = K.zero
    rw [sum_zero l, K.zero_add]

theorem mul_sum {A : Type} (c : R) (f : A → R) : ∀ l, K.mul c (sum K f l) = sum K (fun a => K.mul c (f a)) l
  | [] => mul_zero' K c
  | a :: l => by
    show K.mul c (K.add (f a) (sum K f l)) = K.add (K.mul c (f a)) (sum K (fun a => K.mul c (f a)) l)
    rw [K.distrib, mul_sum c f l]

theorem sum_mul {A : Type} (c : R) (f : A → R) (l : List A) :
    K.mul (sum K f l) c = sum K (fun a => K.mul (f a) c) l := by
  rw [K.mul_comm, mul_sum]
  exact sum_ext K _ _ (fun a => K.mul_comm _ _) l

theorem sum_swap {A B : Type} (g : A → B → R) (bs : List B) :
    ∀ as : List A, sum K (fun a => sum K (fun b => g a b) bs) as = sum K (fun b => sum K (fun a => g a b) as) bs
  | [] => (sum_zero K bs).symm
  | a :: as => by
    show K.add (sum K (fun b => g a b) bs) (sum K (fun a => sum K (fun b => g a b) bs) as)
      = sum K (fun b => K.add (g a b) (sum K (fun a => g a b) as)) bs
    rw [sum_swap g bs as, sum_add]

/-- The product of two sums is a double sum. -/
theorem sum_mul_sum {A B : Type} (f : A → R) (g : B → R) (as : List A) (bs : List B) :
    K.mul (sum K f as) (sum K g bs) = sum K (fun a => sum K (fun b => K.mul (f a) (g b)) bs) as := by
  rw [sum_mul]
  exact sum_ext K _ _ (fun a => mul_sum K (f a) g bs) as

/-- The sum of a constant = adding it length times. -/
theorem sum_const {A : Type} (c : R) : ∀ l : List A, sum K (fun _ => c) l = sum K (fun _ => c) (rng l.length)
  | [] => rfl
  | _ :: l => by
    show K.add c (sum K (fun _ => c) l) = sum K (fun _ => c) (rng l.length ++ [l.length])
    rw [sum_const c l, sum_append, sum_cons, sum_nil, add_zero', K.add_comm]

theorem sum_rng_succ (f : Nat → R) (n : Nat) : sum K f (rng (n + 1)) = K.add (sum K f (rng n)) (f n) := by
  show sum K f (rng n ++ [n]) = _
  rw [sum_append, sum_cons, sum_nil, add_zero']

theorem app_nil {A : Type} : ∀ l : List A, l ++ [] = l
  | [] => rfl
  | a :: l => congrArg (a :: ·) (app_nil l)

theorem app_assoc {A : Type} : ∀ l m k : List A, l ++ m ++ k = l ++ (m ++ k)
  | [], _, _ => rfl
  | a :: l, m, k => congrArg (a :: ·) (app_assoc l m k)

theorem map_app {A B : Type} (g : A → B) : ∀ l m : List A, (l ++ m).map g = l.map g ++ m.map g
  | [], _ => rfl
  | a :: l, m => congrArg (g a :: ·) (map_app g l m)

theorem rng_add (m : Nat) : ∀ n, rng (m + n) = rng m ++ (rng n).map (fun i => m + i)
  | 0 => (app_nil _).symm
  | n + 1 => by
    show rng (m + n) ++ [m + n] = rng m ++ (rng n ++ [n]).map (fun i => m + i)
    rw [rng_add m n, map_app, app_assoc]
    rfl

/-- Σ_{i<m+n} f i = Σ_{i<m} f i + Σ_{j<n} f (m+j). -/
theorem sum_rng_add (f : Nat → R) (m n : Nat) :
    sum K f (rng (m + n)) = K.add (sum K f (rng m)) (sum K (fun j => f (m + j)) (rng n)) := by
  rw [rng_add, sum_append, sum_map]

/-- Splitting in two by a condition. -/
theorem sum_filter {A : Type} (p : A → Bool) (f : A → R) :
    ∀ l : List A, sum K f l = K.add (sum K (fun a => cond (p a) (f a) K.zero) l) (sum K (fun a => cond (p a) K.zero (f a)) l)
  | [] => (K.zero_add _).symm
  | a :: l => by
    show K.add (f a) (sum K f l) = K.add (K.add (cond (p a) (f a) K.zero) (sum K (fun a => cond (p a) (f a) K.zero) l))
      (K.add (cond (p a) K.zero (f a)) (sum K (fun a => cond (p a) K.zero (f a)) l))
    rw [add_mid4, ← sum_filter p f l]
    cases p a
    · show K.add (f a) _ = K.add (K.add K.zero (f a)) _; rw [K.zero_add]
    · show K.add (f a) _ = K.add (K.add (f a) K.zero) _; rw [add_zero']

end Semi

/-! ## Reindexing -/

section Bij
variable {R : Type} (K : CSemi R)

/-- Reindexing: if l' = l.map σ then Σ_{b∈l'} f b = Σ_{a∈l} f (σ a). -/
theorem sum_bij {A B : Type} (f : B → R) (σ : A → B) (l : List A) (l' : List B) (h : l' = l.map σ) :
    sum K f l' = sum K (fun a => f (σ a)) l := by
  rw [h, sum_map]

end Bij

/-! ## Order -/

/-- A preorder compatible with addition, not necessarily total: a ≤ b, c ≤ d ⇒ a + c ≤ b + d, 0 ≤ 0. -/
structure Le {R : Type} (K : CSemi R) where
  le : R → R → Prop
  refl : ∀ a, le a a
  add_le_add : ∀ a b c d, le a b → le c d → le (K.add a c) (K.add b d)

theorem sum_le {R : Type} (K : CSemi R) (L : Le K) {A : Type} (f g : A → R) :
    ∀ l : List A, (∀ a, a ∈ l → L.le (f a) (g a)) → L.le (sum K f l) (sum K g l)
  | [], _ => L.refl _
  | a :: l, h => L.add_le_add _ _ _ _ (h a (List.Mem.head l)) (sum_le K L f g l (fun b hb => h b (List.Mem.tail a hb)))

/-- ≤ on the natural numbers (Nat.le is an inductive definition, so no axioms). -/
theorem nat_add_le_add : ∀ a b c d : Nat, a ≤ b → c ≤ d → a + c ≤ b + d := by
  intro a b c d h1 h2
  induction h2 with
  | refl =>
    induction h1 with
    | refl => exact Nat.le.refl
    | step _ ih =>
      show a + c ≤ (_ + 1) + c
      rw [show ∀ x : Nat, (x + 1) + c = (x + c) + 1 from fun x => by lib_nat]
      exact Nat.le.step ih
  | step _ ih => exact Nat.le.step ih

def natLe : Le natS where
  le := Nat.le
  refl := fun _ => Nat.le.refl
  add_le_add := nat_add_le_add

/-! ## Commutative rings -/

section Ring
variable {R : Type} (K : DetChain.CRing R)

/-- A commutative ring as a commutative semiring. -/
def toSemi : CSemi R where
  add := K.add
  mul := K.mul
  zero := K.zero
  one := K.one
  add_assoc := K.add_assoc
  add_comm := K.add_comm
  zero_add := K.zero_add
  mul_assoc := K.mul_assoc
  mul_comm := K.mul_comm
  one_mul := K.one_mul
  distrib := K.distrib
  zero_mul := DetChain.zero_mul' K

theorem sum_neg {A : Type} (f : A → R) :
    ∀ l, sum (toSemi K) (fun a => K.neg (f a)) l = K.neg (sum (toSemi K) f l)
  | [] => (LibRing.neg_zero' K).symm
  | a :: l => by
    show K.add (K.neg (f a)) (sum (toSemi K) (fun a => K.neg (f a)) l) = K.neg (K.add (f a) (sum (toSemi K) f l))
    rw [sum_neg f l, LibRing.neg_add']

theorem sum_sub {A : Type} (f g : A → R) (l : List A) :
    sum (toSemi K) (fun a => LibRing.sub K (f a) (g a)) l = LibRing.sub K (sum (toSemi K) f l) (sum (toSemi K) g l) := by
  show sum (toSemi K) (fun a => (toSemi K).add (f a) (K.neg (g a))) l = K.add _ (K.neg _)
  rw [sum_add, sum_neg]; rfl

/-- **Telescoping sum.** Σ_{i<n} (f(i+1) − f i) = f n − f 0. -/
theorem telescope (f : Nat → R) : ∀ n,
    sum (toSemi K) (fun i => LibRing.sub K (f (i + 1)) (f i)) (rng n) = LibRing.sub K (f n) (f 0)
  | 0 => by show K.zero = K.add (f 0) (K.neg (f 0)); rw [K.add_neg]
  | n + 1 => by
    rw [sum_rng_succ, telescope f n]
    show K.add (LibRing.sub K (f n) (f 0)) (LibRing.sub K (f (n + 1)) (f n)) = LibRing.sub K (f (n + 1)) (f 0)
    lib_ring

end Ring

/-! ## Tests -/

/-- Gauss: 2 Σ_{i<n} i = n(n−1), in natural numbers 2 Σ_{i<n+1} i = (n+1) n. -/
theorem gauss : ∀ n : Nat, 2 * sum natS (fun i => i) (rng (n + 1)) = (n + 1) * n
  | 0 => rfl
  | n + 1 => by
    rw [sum_rng_succ]
    show 2 * (sum natS (fun i => i) (rng (n + 1)) + (n + 1)) = (n + 1 + 1) * (n + 1)
    rw [show 2 * (sum natS (fun i => i) (rng (n + 1)) + (n + 1))
        = 2 * sum natS (fun i => i) (rng (n + 1)) + 2 * (n + 1) by lib_nat, gauss n]
    lib_nat

end LibSum

#print axioms LibSum.sum_append
#print axioms LibSum.sum_swap
#print axioms LibSum.sum_mul_sum
#print axioms LibSum.sum_rng_add
#print axioms LibSum.sum_filter
#print axioms LibSum.sum_le
#print axioms LibSum.telescope
#print axioms LibSum.gauss
