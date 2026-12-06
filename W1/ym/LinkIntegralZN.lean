/-
  ym/LinkIntegralZN — T45, cycle 8 (S2b for G = ℤ_N, every N): open polymers vanish.

  Link values v ∈ {0, …, N−1}, U = ζ^v with ζ^N = 1. Configurations of L links: cfgs V L (all lists).
    sum_cons_all     Σ_{c ∈ cons_all V cs} F c = Σ_{v ∈ V} Σ_{c ∈ cs} F (v :: c)
    sum_prod_factor  Σ_{c ∈ V^L} Π_l f_l(c_l) = Π_l Σ_{v ∈ V} f_l(v)
    geom_zero        in a ring without zero divisors: x^N = 1, x ≠ 1  ⇒  Σ_{v < N} x^v = 0
    open_vanishes    if the multiplicity n of some link has ζ^n ≠ 1, the link integral of the polymer is 0
  For N = 2 this is LinkIntegral. Non-abelian groups need character orthogonality.

  Lean 4 core only, proofs by hand, no axioms.
-/
import W1.YMChain
import W1.lang.Frobenius

namespace LinkIntegralZN

open YMChain

variable {R : Type} (K : DetChain.CRing R)

abbrev pw := Frobenius.pw K

def cons_all {A : Type} : List A → List (List A) → List (List A)
  | [], _ => []
  | v :: V, cs => cs.map (List.cons v) ++ cons_all V cs

def cfgs {A : Type} (V : List A) : Nat → List (List A)
  | 0 => [[]]
  | L + 1 => cons_all V (cfgs V L)

def prodF {A : Type} : List (A → R) → List A → R
  | [], _ => K.one
  | _ :: _, [] => K.one
  | f :: fs, b :: c => K.mul (f b) (prodF fs c)

def prodSum {A : Type} (V : List A) : List (A → R) → R
  | [] => K.one
  | f :: fs => K.mul (sumK K f V) (prodSum V fs)

theorem sumK_app {A : Type} (f : A → R) : ∀ l m : List A, sumK K f (l ++ m) = K.add (sumK K f l) (sumK K f m)
  | [], m => (K.zero_add _).symm
  | a :: l, m => by
    show K.add (f a) (sumK K f (l ++ m)) = K.add (K.add (f a) (sumK K f l)) (sumK K f m)
    rw [sumK_app f l m, K.add_assoc]

theorem sumK_map {A B : Type} (f : B → R) (g : A → B) : ∀ l : List A, sumK K f (l.map g) = sumK K (fun a => f (g a)) l
  | [] => rfl
  | a :: l => by
    show K.add (f (g a)) (sumK K f (l.map g)) = K.add (f (g a)) (sumK K (fun a => f (g a)) l)
    rw [sumK_map f g l]

theorem sum_cons_all {A : Type} (F : List A → R) (cs : List (List A)) :
    ∀ V : List A, sumK K F (cons_all V cs) = sumK K (fun v => sumK K (fun c => F (v :: c)) cs) V
  | [] => rfl
  | v :: V => by
    show sumK K F (cs.map (List.cons v) ++ cons_all V cs) = K.add (sumK K (fun c => F (v :: c)) cs) _
    rw [sumK_app, sumK_map, sum_cons_all F cs V]

/-- **Sum over a product space factorises.** -/
theorem sum_prod_factor {A : Type} (V : List A) : ∀ fs : List (A → R),
    sumK K (prodF K fs) (cfgs V fs.length) = prodSum K V fs
  | [] => by show K.add K.one K.zero = K.one; exact DetChain.add_zero' K _
  | f :: fs => by
    show sumK K (prodF K (f :: fs)) (cons_all V (cfgs V fs.length)) = K.mul (sumK K f V) (prodSum K V fs)
    rw [sum_cons_all]
    show sumK K (fun v => sumK K (fun c => K.mul (f v) (prodF K fs c)) (cfgs V fs.length)) V = _
    have e : ∀ v, sumK K (fun c => K.mul (f v) (prodF K fs c)) (cfgs V fs.length) = K.mul (f v) (prodSum K V fs) :=
      fun v => by rw [← mul_sumK, sum_prod_factor V fs]
    rw [sumK_ext K _ _ e V, ← sumK_mul]

def rng : Nat → List Nat
  | 0 => []
  | N + 1 => rng N ++ [N]

theorem geom_shift (x : R) : ∀ N, K.mul x (sumK K (pw K x) (rng N)) = K.add (sumK K (pw K x) (rng N)) (K.add (pw K x N) (K.neg K.one))
  | 0 => by
    show K.mul x K.zero = K.add K.zero (K.add K.one (K.neg K.one))
    rw [DetChain.mul_zero, K.add_neg, K.zero_add]
  | N + 1 => by
    show K.mul x (sumK K (pw K x) (rng N ++ [N])) = K.add (sumK K (pw K x) (rng N ++ [N])) (K.add (K.mul (pw K x N) x) (K.neg K.one))
    rw [sumK_app, K.distrib, geom_shift x N]
    show K.add (K.add (sumK K (pw K x) (rng N)) (K.add (pw K x N) (K.neg K.one))) (K.mul x (K.add (pw K x N) K.zero))
      = K.add (K.add (sumK K (pw K x) (rng N)) (K.add (pw K x N) K.zero)) (K.add (K.mul (pw K x N) x) (K.neg K.one))
    rw [DetChain.add_zero', K.mul_comm x (pw K x N), K.add_assoc (sumK K (pw K x) (rng N)),
      K.add_assoc (pw K x N) (K.neg K.one), K.add_assoc (sumK K (pw K x) (rng N)) (pw K x N),
      K.add_comm (K.neg K.one) (K.mul (pw K x N) x)]

/-- **Geometric sums of an N-th root of unity vanish** (no zero divisors, `x ≠ 1`). -/
theorem geom_zero (hK : DetChain.NoZD K) (x : R) (N : Nat) (hN : pw K x N = K.one) (hx : x ≠ K.one) :
    sumK K (pw K x) (rng N) = K.zero := by
  have e := geom_shift K x N
  rw [hN, K.add_neg, DetChain.add_zero'] at e
  -- (x − 1) S = 0
  have e2 : K.mul (K.add x (K.neg K.one)) (sumK K (pw K x) (rng N)) = K.zero := by
    rw [DetChain.right_distrib, e, DetChain.neg_mul_left, K.one_mul, K.add_neg]
  cases hK _ _ e2 with
  | inl h =>
    apply absurd _ hx
    have := congrArg (fun t => K.add t K.one) h
    show x = K.one
    have h' : K.add (K.add x (K.neg K.one)) K.one = K.add K.zero K.one := this
    rw [K.add_assoc, DetChain.add_neg' K K.one, DetChain.add_zero', K.zero_add] at h'
    exact h'
  | inr h => exact h

theorem pw_one (n : Nat) : pw K K.one n = K.one := by
  induction n with
  | zero => rfl
  | succ n ih => show K.mul (pw K K.one n) K.one = K.one; rw [ih, K.one_mul]

theorem pw_add (x : R) (a : Nat) : ∀ b, pw K x (a + b) = K.mul (pw K x a) (pw K x b)
  | 0 => by show pw K x a = K.mul (pw K x a) K.one; rw [K.mul_comm, K.one_mul]
  | b + 1 => by
    show K.mul (pw K x (a + b)) x = K.mul (pw K x a) (K.mul (pw K x b) x)
    rw [pw_add x a b, K.mul_assoc]

theorem pw_pow (x : R) (a : Nat) : ∀ b, pw K (pw K x a) b = pw K x (a * b)
  | 0 => rfl
  | b + 1 => by
    show K.mul (pw K (pw K x a) b) (pw K x a) = pw K x (a * b + a)
    rw [pw_pow x a b, pw_add]

theorem prodSum_zero_at (V : List Nat) (f : Nat → R) (hf : sumK K f V = K.zero) (post : List (Nat → R)) :
    ∀ pre : List (Nat → R), prodSum K V (pre ++ f :: post) = K.zero
  | [] => by show K.mul (sumK K f V) (prodSum K V post) = K.zero; rw [hf, DetChain.zero_mul']
  | g :: pre => by
    show K.mul (sumK K g V) (prodSum K V (pre ++ f :: post)) = K.zero
    rw [prodSum_zero_at V f hf post pre, DetChain.mul_zero]

/-- **Open polymers vanish (ℤ_N).** A link of multiplicity `n` carries `u^n = ζ^(n v)`; if `ζ^n ≠ 1` its
    sum over `v < N` is zero, and so is the whole link integral. -/
theorem open_vanishes (hK : DetChain.NoZD K) (ζ : R) (N n : Nat) (hζ : pw K ζ N = K.one)
    (hn : pw K ζ n ≠ K.one) (pre post : List (Nat → R)) :
    sumK K (prodF K (pre ++ (fun v => pw K (pw K ζ n) v) :: post))
      (cfgs (rng N) (pre ++ (fun v => pw K (pw K ζ n) v) :: post).length) = K.zero := by
  rw [sum_prod_factor]
  have hx : pw K (pw K ζ n) N = K.one := by
    rw [pw_pow, Nat.mul_comm, ← pw_pow, hζ, pw_one]
  exact prodSum_zero_at K (rng N) _ (geom_zero K hK (pw K ζ n) N hx hn) post pre

end LinkIntegralZN

#print axioms LinkIntegralZN.sumK_app
#print axioms LinkIntegralZN.sumK_map
#print axioms LinkIntegralZN.sum_cons_all
#print axioms LinkIntegralZN.sum_prod_factor
#print axioms LinkIntegralZN.geom_shift
#print axioms LinkIntegralZN.geom_zero
#print axioms LinkIntegralZN.pw_one
#print axioms LinkIntegralZN.pw_add
#print axioms LinkIntegralZN.pw_pow
#print axioms LinkIntegralZN.prodSum_zero_at
#print axioms LinkIntegralZN.open_vanishes
