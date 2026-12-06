/-
  lang/SymNLocal — T43, cycle 8 (functoriality, local, unramified): Sym^n : GL2 → GL_(n+1), every n.

  Satake data of Sym^n: the multiset {α^(n−i) β^i}, listed recursively as
      symL 0 = [1],  symL 1 = [α, β],  symL (n+2) = [α^(n+2), β^(n+2)] ++ (αβ) · symL n.
  General facts about Satake polynomials (any commutative ring):
    cf_append    cf (l₁ ++ l₂) = cf l₁ * cf l₂        (Cauchy product)
    cf_scale     cf (d · l) k = d^k · cf l k
    psum_eq      power sums α^n + β^n satisfy s(n+2) = t s(n+1) − d s(n), t = α + β, d = αβ
  Hence (symn_poly) the Sym^n Satake polynomial equals Q_n(t, d), a polynomial in (t, d) alone:
      Q_(n+2) = (1 − s_(n+2) X + d^(n+2) X²) · Q_n(d X),
  and (symn_lift) the lifted GL_(n+1) eigen-system at p is the unique solution of conv (Q_n) h = δ:
  determined by the GL2 data (a(p), p^(k−1)χ(p)). Checked first for n ≤ 6 on random integers.

  Lean 4 core only, proofs by hand, no axioms.
-/
import W1.lang.GLnLocal
import W1.lang.Frobenius
import W1.lang.Sym2Local

namespace SymNLocal

open GLnLocal

variable {R : Type} (K : DetChain.CRing R)

abbrev pw := Frobenius.pw K

theorem cf_nil (k : Nat) : cf K [] k = delta K k := by cases k <;> rfl

theorem conv_delta_left (h : Nat → R) : ∀ k, conv K (delta K) h k = h k
  | 0 => K.one_mul _
  | k + 1 => by
    show K.add (K.mul K.one (h (k + 1))) (conv K (fun i => delta K (i + 1)) h k) = h (k + 1)
    rw [K.one_mul, show conv K (fun i => delta K (i + 1)) h k = K.zero from conv_zero_left K _ h (fun _ => rfl) k,
      DetChain.add_zero']

theorem conv_sR_left (c h : Nat → R) : ∀ k, conv K (sR K c) h k = sR K (conv K c h) k
  | 0 => DetChain.zero_mul' K _
  | k + 1 => by
    show K.add (K.mul K.zero (h (k + 1))) (conv K (fun i => sR K c (i + 1)) h k) = conv K c h k
    rw [DetChain.zero_mul', K.zero_add]
    exact conv_ext_left K _ _ _ (fun i => rfl) k

theorem sR_ext (f g : Nat → R) (hfg : ∀ i, f i = g i) : ∀ k, sR K f k = sR K g k
  | 0 => rfl
  | k + 1 => hfg k

theorem mid4' (a b c d : R) : K.mul (K.mul a b) (K.mul c d) = K.mul (K.mul a c) (K.mul b d) := by
  rw [K.mul_assoc, ← K.mul_assoc b c d, K.mul_comm b c, K.mul_assoc c b d, ← K.mul_assoc]

theorem neg_mul_eq (a x : R) : K.neg (K.mul a x) = K.mul (K.neg a) x := (DetChain.neg_mul_left K a x).symm

/-- **The Satake polynomial of a union is the product.** -/
theorem cf_append : ∀ (l₁ l₂ : List R) (k : Nat), cf K (l₁ ++ l₂) k = conv K (cf K l₁) (cf K l₂) k
  | [], l₂, k => by
    rw [conv_ext_left K _ _ _ (cf_nil K) k, conv_delta_left]
    rfl
  | a :: l₁, l₂, k => by
    show cf K (a :: (l₁ ++ l₂)) k = _
    rw [cf_cons, conv_ext_left K _ _ _ (cf_cons K a l₁) k, conv_add_left,
      conv_ext_left K (fun i => K.neg (K.mul a (sR K (cf K l₁) i))) (fun i => K.mul (K.neg a) (sR K (cf K l₁) i)) _
        (fun i => neg_mul_eq K _ _) k, conv_smul_left, conv_sR_left, cf_append l₁ l₂ k,
      sR_ext K _ _ (fun i => cf_append l₁ l₂ i) k, neg_mul_eq]

/-- **Scaling the Satake data by d multiplies the k-th coefficient by d^k.** -/
theorem cf_scale (d : R) : ∀ (l : List R) (k : Nat), cf K (l.map (K.mul d)) k = K.mul (pw K d k) (cf K l k)
  | [], k => by
    cases k with
    | zero => exact (K.one_mul K.one).symm
    | succ k => exact (DetChain.mul_zero K _).symm
  | a :: l, k => by
    cases k with
    | zero => show cf K (l.map (K.mul d)) 0 = K.mul K.one (cf K l 0); rw [cf_scale d l 0]; rfl
    | succ k =>
      show K.add (cf K (l.map (K.mul d)) (k + 1)) (K.neg (K.mul (K.mul d a) (cf K (l.map (K.mul d)) k)))
        = K.mul (K.mul (pw K d k) d) (K.add (cf K l (k + 1)) (K.neg (K.mul a (cf K l k))))
      rw [cf_scale d l (k + 1), cf_scale d l k, K.distrib]
      show K.add (K.mul (K.mul (pw K d k) d) (cf K l (k + 1))) (K.neg (K.mul (K.mul d a) (K.mul (pw K d k) (cf K l k))))
        = K.add (K.mul (K.mul (pw K d k) d) (cf K l (k + 1))) (K.mul (K.mul (pw K d k) d) (K.neg (K.mul a (cf K l k))))
      congr 1
      rw [K.mul_comm (K.mul (pw K d k) d) (K.neg _), DetChain.neg_mul_left]
      congr 1
      rw [K.mul_comm d a, mid4' K a d, mid4' K a (cf K l k), K.mul_comm d (cf K l k)]

theorem neg_zero'' : K.neg K.zero = K.zero := (DetChain.neg_unique K _ _ (K.zero_add K.zero)).symm

/-- Two parameters: `cf [a, b] = 1, −(a + b), ab, 0, …`. -/
def B2 (s p : R) : Nat → R
  | 0 => K.one
  | 1 => K.neg s
  | 2 => p
  | _ + 3 => K.zero

theorem cf2 (a b : R) : ∀ k, cf K [a, b] k = B2 K (K.add a b) (K.mul a b) k
  | 0 => rfl
  | 1 => by
    show K.add (K.add K.zero (K.neg (K.mul b K.one))) (K.neg (K.mul a K.one)) = K.neg (K.add a b)
    rw [K.zero_add, K.mul_comm b K.one, K.mul_comm a K.one, K.one_mul, K.one_mul,
      Sym2Local.neg_add_distrib K a b, K.add_comm]
  | 2 => by
    show K.add (K.add K.zero (K.neg (K.mul b K.zero))) (K.neg (K.mul a (K.add K.zero (K.neg (K.mul b K.one)))))
      = K.mul a b
    rw [DetChain.mul_zero, neg_zero'', K.zero_add, K.zero_add, K.mul_comm b K.one, K.one_mul, K.zero_add,
      Sym2Local.mul_neg' K a b, DetChain.neg_neg']
  | k + 3 => by
    show K.add (K.add K.zero (K.neg (K.mul b K.zero))) (K.neg (K.mul a (K.add K.zero (K.neg (K.mul b K.zero)))))
      = K.zero
    rw [DetChain.mul_zero, neg_zero'', K.zero_add, DetChain.mul_zero, neg_zero'', K.zero_add]

/-- Power sums from `(t, d)`: `s 0 = 2`, `s 1 = t`, `s (n+2) = t s(n+1) − d s(n)`. -/
def psum (t d : R) : Nat → R
  | 0 => K.add K.one K.one
  | 1 => t
  | n + 2 => K.add (K.mul t (psum t d (n + 1))) (K.neg (K.mul d (psum t d n)))

theorem cancel4 (P U V Q : R) : K.add (K.add (K.add P U) (K.add V Q)) (K.neg (K.add V U)) = K.add P Q := by
  rw [K.add_comm V Q, DetChain.add_mid4, K.add_comm U V, K.add_assoc, K.add_neg, DetChain.add_zero']

theorem psum_eq (α β : R) : ∀ n, psum K (K.add α β) (K.mul α β) n = K.add (pw K α n) (pw K β n)
  | 0 => rfl
  | 1 => by show K.add α β = K.add (K.mul K.one α) (K.mul K.one β); rw [K.one_mul, K.one_mul]
  | n + 2 => by
    show K.add (K.mul (K.add α β) (psum K (K.add α β) (K.mul α β) (n + 1)))
        (K.neg (K.mul (K.mul α β) (psum K (K.add α β) (K.mul α β) n)))
      = K.add (K.mul (K.mul (pw K α n) α) α) (K.mul (K.mul (pw K β n) β) β)
    rw [psum_eq α β (n + 1), psum_eq α β n]
    show K.add (K.mul (K.add α β) (K.add (K.mul (pw K α n) α) (K.mul (pw K β n) β)))
        (K.neg (K.mul (K.mul α β) (K.add (pw K α n) (pw K β n)))) = _
    rw [DetChain.right_distrib, K.distrib, K.distrib, K.distrib]
    have u : K.mul α (K.mul (pw K β n) β) = K.mul (K.mul α β) (pw K β n) := by
      rw [K.mul_comm (pw K β n) β, ← K.mul_assoc]
    have v : K.mul β (K.mul (pw K α n) α) = K.mul (K.mul α β) (pw K α n) := by
      rw [K.mul_comm (pw K α n) α, ← K.mul_assoc, K.mul_comm β α]
    rw [u, v, K.mul_comm α (K.mul (pw K α n) α), K.mul_comm β (K.mul (pw K β n) β)]
    exact cancel4 K _ _ _ _

def symL (α β : R) : Nat → List R
  | 0 => [K.one]
  | 1 => [α, β]
  | n + 2 => [pw K α (n + 2), pw K β (n + 2)] ++ (symL α β n).map (K.mul (K.mul α β))

/-- The Sym^n Satake polynomial as a function of `(t, d)` only. -/
def Q (t d : R) : Nat → Nat → R
  | 0 => cf K [K.one]
  | 1 => B2 K t d
  | n + 2 => conv K (B2 K (psum K t d (n + 2)) (pw K d (n + 2))) (fun j => K.mul (pw K d j) (Q t d n j))

/-- **The Sym^n Satake polynomial depends only on (t, d).** -/
theorem symn_poly (α β : R) : ∀ n k, cf K (symL K α β n) k = Q K (K.add α β) (K.mul α β) n k
  | 0, _ => rfl
  | 1, k => cf2 K α β k
  | n + 2, k => by
    show cf K ([pw K α (n + 2), pw K β (n + 2)] ++ (symL K α β n).map (K.mul (K.mul α β))) k
      = conv K (B2 K (psum K (K.add α β) (K.mul α β) (n + 2)) (pw K (K.mul α β) (n + 2)))
          (fun j => K.mul (pw K (K.mul α β) j) (Q K (K.add α β) (K.mul α β) n j)) k
    rw [cf_append]
    have hB : ∀ j, cf K [pw K α (n + 2), pw K β (n + 2)] j
        = B2 K (psum K (K.add α β) (K.mul α β) (n + 2)) (pw K (K.mul α β) (n + 2)) j := fun j => by
      rw [cf2, psum_eq, show pw K (K.mul α β) (n + 2) = K.mul (pw K α (n + 2)) (pw K β (n + 2)) from
        Frobenius.pw_mul K α β (n + 2)]
    rw [conv_ext_left K _ _ _ hB k]
    exact conv_ext K _ _ _ (fun j => by rw [cf_scale, symn_poly α β n j]) k

theorem cf_zero : ∀ l : List R, cf K l 0 = K.one
  | [] => rfl
  | _ :: l => cf_zero l

/-- **Local Sym^n functoriality.** The lifted GL_(n+1) eigen-system at `p` is the unique solution of
    `conv (Q_n(t, d)) h = δ`, hence a function of the GL2 data `(t, d)`. -/
theorem symn_lift (α β : R) (n : Nat) (g : Nat → R)
    (hg : ∀ k, conv K (Q K (K.add α β) (K.mul α β) n) g k = delta K k) :
    ∀ k, hk K (symL K α β n) k = g k := fun k =>
  conv_unique K (Q K (K.add α β) (K.mul α β) n) _ g
    ((symn_poly K α β n 0).symm.trans (cf_zero K _))
    (fun j => (conv_ext_left K _ _ _ (fun i => (symn_poly K α β n i).symm) j).trans
      (conv_cf_hk K (symL K α β n) j)) hg k k (Nat.le_refl k)

end SymNLocal

#print axioms SymNLocal.cf_nil
#print axioms SymNLocal.conv_delta_left
#print axioms SymNLocal.conv_sR_left
#print axioms SymNLocal.sR_ext
#print axioms SymNLocal.mid4'
#print axioms SymNLocal.neg_mul_eq
#print axioms SymNLocal.cf_append
#print axioms SymNLocal.cf_scale
#print axioms SymNLocal.neg_zero''
#print axioms SymNLocal.cf2
#print axioms SymNLocal.cancel4
#print axioms SymNLocal.psum_eq
#print axioms SymNLocal.symn_poly
#print axioms SymNLocal.cf_zero
#print axioms SymNLocal.symn_lift
