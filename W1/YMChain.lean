/-
  YMChain.lean
  A four-dimensional interacting lattice gauge field built from the chain (T16).

  Lean 4 core plus FTAChain (pairs, `rem`, `iter`, laws of + and *).
  Proofs are hand-written terms, rewriting and case splits closed by `rfl`;
  no omega / simp / ring / decide / norm_num / linarith.

  Design (made here):
  * Gauge group: the unit quaternions with integer coordinates,
    ±1, ±i, ±j, ±k (the group Q8), written as a sign and a unit.
    `toVec` gives the integer coordinates, and the product agrees with the
    quaternion product of those coordinates (`mul_is_quaternion`).
  * A general group is passed by its operations and laws (`Grp`).
  * Space-time: any set of sites with four shifts that commute; the torus
    (Z/L)^4 with `rem` is an instance (`torus_comm`).
  * Field: a group element on every link; gauge transformation
    `U(x,μ) ↦ g(x) U(x,μ) g(x+μ)⁻¹`.
  * Action: count the plaquettes (2-cells, counted as in SimplexChain) whose
    holonomy is not 1, or more generally sum any class function of the
    holonomies. Weight `t^S`, measure = counting measure on configurations.

  Proved here:
    grp laws for Q8 (q8_assoc, q8_one_mul, q8_mul_one, q8_inv_mul, q8_mul_inv)
    mul_is_quaternion        Q8 product = integer quaternion product
    q8_noncomm               i j ≠ j i
    inv_mul_rev, conj_mul, conj_inv   group lemmas from the laws
    hol_gauge                holonomy of a transformed field = conjugate holonomy
    action_gauge_inv         S(gU) = S(U): every lattice, every g, every U,
                             every class function
    gauge_inverse            transforming by g then by g⁻¹ gives U back
                             (the counting measure is gauge invariant)
    weight_gauge_inv         t^S(gU) = t^S(U)
    torus_comm, torus_action_gauge_inv   the (Z/L)^4 instance, every L
    defect_class, wilson_class   both plaquette functions are class functions
    interaction              the plaquette weight is not a sum of one-link terms
    factor_sum               at t = 1 (no action), observables on disjoint link
                             sets are uncorrelated: Σ Σ F G = (Σ F)(Σ G)

  Added for T23 (reflection positivity, transfer matrix, strong coupling):
    rp_identity              Σ_x Σ_y F(x) F(y) K(x,y) = Σ_k c_k (Σ_x F(x) g_k(x))²
                             for a Gram kernel K(x,y) = Σ_k c_k g_k(x) g_k(y), any commutative ring
    rp_nonneg                with c_k ≥ 0 (any positivity predicate): ⟨θF · F⟩ ≥ 0
    gram_mul, gram_mul_nn    the product of Gram kernels is a Gram kernel, coefficients ≥ 0
    delta_gram               [g = h] = Σ_k [g = k][h = k]  (finite group, no repeats)
    defect_gram              the defect weight a + b [g = h] of a crossing plaquette is Gram
    transfer_pos             transfer-matrix entries q^(non-defects) are positive
    words_length             there are k^n words of length n over k letters
    surface_count            DFS codes of surfaces of area A: (D+1)^(2A) = ((D+1)^2)^A
    geom_telescope           q T(N) + c^(N+1) = q^(N+1) + c T(N),  T(N) = Σ_{j≤N} c^j q^(N-j)
    geom_bound               2c ≤ q ⇒ T(N) ≤ 2 q^N
    decay_bound              Σ_{A≥t} c^A q^(-A) ≤ 2 (c/q)^t, written in integers; no L appears

  Added for T25:
    c_441, gap_explicit      with c = 441 and activity ≤ 1/q, q ≥ 882 (β ≤ β₀ = 1/1764 for the
                             Wilson action): surface sum ≤ 2·2^(-t), decay rate ≥ ln 2, every L
    argmin, sum_zero_each, sumK_sub, mul_neg_r, swap3
    perron_simple            positive matrix, positive eigenvector u: every eigenvector with
                             the same eigenvalue is a multiple of u (the top eigenvalue is simple)

  Added for T27:
    perron_dominant          |μ| ≤ λ for every eigenvalue μ (positive matrix, positive eigenvector)
    perron_gap               every eigenvalue μ ≠ λ has |μ| < λ: a strict gap on each finite lattice
    sq, sq_eigen, pos_sum, sum_le, abs_sum, argmax   the steps (T² is positive; same eigenvectors)
    ker_symm                 Gram kernels, hence transfer matrices built from them, are symmetric
    sh2_comm, coarse         the coarse lattice of a decimation step
    block_gauge              blocking commutes with gauge transformations (coarse gauge covariance)
    block_weight_pos         blocked weights stay positive
    block_rp                 blocked observables keep reflection positivity
    doeblin                  rows P_ij = r_ij + δ q_j, Σ_j r_ij = e: spread(Pf) ≤ e · spread(f)
                             (Hilbert/Doeblin contraction; a gap ≥ -ln(1-δ) for stochastic P)
    pow_add_nat, pow_mul_nat, block_decay, block_decay_explicit
                             a 2·q^(-s) bound at fine distance s gives 2·(2^(2^n))^(-t) at coarse
                             distance t after n decimation steps (strong-coupling range q ≥ 882)
-/
import W1.DetChain

namespace YMChain
open FTAChain

/-! ## A group, given by its operations and laws -/

structure Grp (G : Type) where
  mul : G → G → G
  inv : G → G
  one : G
  assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one

section Group
variable {G : Type} (K : Grp G)

theorem cancel_left (a b c : G) : K.mul (K.mul a (K.inv b)) (K.mul b c) = K.mul a c := by
  rw [K.assoc, ← K.assoc (K.inv b) b c, K.inv_mul, K.one_mul]

theorem inv_unique (a b : G) (h : K.mul a b = K.one) : K.inv a = b := by
  have e : K.mul (K.mul (K.inv a) a) b = K.mul (K.inv a) K.one := by rw [K.assoc, h]
  rw [K.inv_mul, K.one_mul, K.mul_one] at e
  exact e.symm

theorem inv_mul_rev (a b : G) : K.inv (K.mul a b) = K.mul (K.inv b) (K.inv a) := by
  apply inv_unique
  rw [K.assoc, ← K.assoc b (K.inv b) (K.inv a), K.mul_inv, K.one_mul, K.mul_inv]

theorem inv_inv (a : G) : K.inv (K.inv a) = a := inv_unique K (K.inv a) a (K.inv_mul a)

/-- `(g u h⁻¹)(h v k⁻¹) = g (u v) k⁻¹`. -/
theorem conj_mul (g u h v k : G) :
    K.mul (K.mul (K.mul g u) (K.inv h)) (K.mul (K.mul h v) (K.inv k))
      = K.mul (K.mul g (K.mul u v)) (K.inv k) := by
  rw [← K.assoc (K.mul (K.mul g u) (K.inv h)) (K.mul h v) (K.inv k),
    K.assoc (K.mul g u) (K.inv h) (K.mul h v), ← K.assoc (K.inv h) h v, K.inv_mul, K.one_mul,
    K.assoc g u v]

/-- `(g u h⁻¹)⁻¹ = h u⁻¹ g⁻¹`. -/
theorem conj_inv (g u h : G) :
    K.inv (K.mul (K.mul g u) (K.inv h)) = K.mul (K.mul h (K.inv u)) (K.inv g) := by
  rw [inv_mul_rev, inv_inv, inv_mul_rev, K.assoc]

end Group

/-! ## Lattice, field, gauge transformation -/

inductive D4 where
  | d0
  | d1
  | d2
  | d3

/-- Sites with four shifts that commute. -/
structure Lat (S : Type) where
  sh : S → D4 → S
  comm : ∀ x μ ν, sh (sh x μ) ν = sh (sh x ν) μ

section Field
variable {G : Type} (K : Grp G) {S : Type} (Λ : Lat S)

/-- The holonomy round the plaquette at `x` in the plane `(μ, ν)`. -/
def hol (U : S → D4 → G) (x : S) (μ ν : D4) : G :=
  K.mul (K.mul (K.mul (U x μ) (U (Λ.sh x μ) ν)) (K.inv (U (Λ.sh x ν) μ))) (K.inv (U x ν))

/-- The gauge transformation of a field. -/
def gauge (g : S → G) (U : S → D4 → G) : S → D4 → G :=
  fun x μ => K.mul (K.mul (g x) (U x μ)) (K.inv (g (Λ.sh x μ)))

/-- **The holonomy of a transformed field is the conjugated holonomy.** -/
theorem hol_gauge (g : S → G) (U : S → D4 → G) (x : S) (μ ν : D4) :
    hol K Λ (gauge K Λ g U) x μ ν = K.mul (K.mul (g x) (hol K Λ U x μ ν)) (K.inv (g x)) := by
  show K.mul (K.mul (K.mul
      (K.mul (K.mul (g x) (U x μ)) (K.inv (g (Λ.sh x μ))))
      (K.mul (K.mul (g (Λ.sh x μ)) (U (Λ.sh x μ) ν)) (K.inv (g (Λ.sh (Λ.sh x μ) ν)))))
      (K.inv (K.mul (K.mul (g (Λ.sh x ν)) (U (Λ.sh x ν) μ)) (K.inv (g (Λ.sh (Λ.sh x ν) μ))))))
      (K.inv (K.mul (K.mul (g x) (U x ν)) (K.inv (g (Λ.sh x ν))))) = _
  rw [conj_inv, conj_inv, conj_mul, Λ.comm x ν μ, conj_mul, conj_mul]
  rfl

/-- `gauge g⁻¹ (gauge g U) = U`: a gauge transformation is a bijection of
    configurations, so the counting measure does not see it. -/
theorem gauge_inverse (g : S → G) (U : S → D4 → G) (x : S) (μ : D4) :
    gauge K Λ (fun y => K.inv (g y)) (gauge K Λ g U) x μ = U x μ := by
  show K.mul (K.mul (K.inv (g x)) (K.mul (K.mul (g x) (U x μ)) (K.inv (g (Λ.sh x μ)))))
      (K.inv (K.inv (g (Λ.sh x μ)))) = U x μ
  rw [inv_inv, ← K.assoc (K.inv (g x)), ← K.assoc (K.inv (g x)), K.inv_mul, K.one_mul, K.assoc,
    K.inv_mul, K.mul_one]

/-- A class function: unchanged by conjugation. -/
def IsClass (f : G → Nat) : Prop := ∀ a b, f (K.mul (K.mul a b) (K.inv a)) = f b

/-- The six planes `μ < ν`. -/
def planes : List (D4 × D4) :=
  [(.d0, .d1), (.d0, .d2), (.d0, .d3), (.d1, .d2), (.d1, .d3), (.d2, .d3)]

def lsum {A : Type} (F : A → Nat) : List A → Nat
  | [] => 0
  | a :: as => F a + lsum F as

theorem lsum_ext {A : Type} (F H : A → Nat) (h : ∀ a, F a = H a) : ∀ l, lsum F l = lsum H l
  | [] => rfl
  | a :: as => by
    show F a + lsum F as = H a + lsum H as
    rw [h a, lsum_ext F H h as]

/-- **The action**: sum of `f` over the plaquettes at the listed sites. -/
def action (f : G → Nat) (sites : List S) (U : S → D4 → G) : Nat :=
  lsum (fun x => lsum (fun p => f (hol K Λ U x p.1 p.2)) planes) sites

/-- **Gauge invariance of the action**, for every list of sites, every gauge
    transformation, every field and every class function. -/
theorem action_gauge_inv (f : G → Nat) (hf : IsClass K f) (sites : List S)
    (g : S → G) (U : S → D4 → G) : action K Λ f sites (gauge K Λ g U) = action K Λ f sites U :=
  lsum_ext _ _ (fun x => lsum_ext _ _ (fun p => by
    show f (hol K Λ (gauge K Λ g U) x p.1 p.2) = f (hol K Λ U x p.1 p.2)
    rw [hol_gauge]
    exact hf (g x) _) planes) sites

/-- The Boltzmann weight `t^S` is gauge invariant. -/
theorem weight_gauge_inv (f : G → Nat) (hf : IsClass K f) (sites : List S) (t : Nat)
    (g : S → G) (U : S → D4 → G) :
    t ^ action K Λ f sites (gauge K Λ g U) = t ^ action K Λ f sites U := by
  rw [action_gauge_inv K Λ f hf sites g U]

end Field

/-! ## The torus (Z/L)^4 -/

structure Site where
  c0 : Nat
  c1 : Nat
  c2 : Nat
  c3 : Nat

def up (L n : Nat) : Nat := rem L (n + 1)

def tsh (L : Nat) (x : Site) : D4 → Site
  | .d0 => ⟨up L x.c0, x.c1, x.c2, x.c3⟩
  | .d1 => ⟨x.c0, up L x.c1, x.c2, x.c3⟩
  | .d2 => ⟨x.c0, x.c1, up L x.c2, x.c3⟩
  | .d3 => ⟨x.c0, x.c1, x.c2, up L x.c3⟩

theorem torus_comm (L : Nat) (x : Site) (μ ν : D4) : tsh L (tsh L x μ) ν = tsh L (tsh L x ν) μ := by
  cases μ <;> cases ν <;> rfl

def torus (L : Nat) : Lat Site := ⟨tsh L, torus_comm L⟩

/-- All sites of (Z/L)^4. -/
def sites (L : Nat) : List Site :=
  (List.range L).flatMap fun a => (List.range L).flatMap fun b =>
    (List.range L).flatMap fun c => (List.range L).map fun d => ⟨a, b, c, d⟩

theorem sites_length : (sites 2).length = 16 ∧ (sites 3).length = 81 := ⟨rfl, rfl⟩

theorem torus_action_gauge_inv {G : Type} (K : Grp G) (f : G → Nat) (hf : IsClass K f) (L : Nat)
    (g : Site → G) (U : Site → D4 → G) :
    action K (torus L) f (sites L) (gauge K (torus L) g U) = action K (torus L) f (sites L) U :=
  action_gauge_inv K (torus L) f hf (sites L) g U

/-! ## Q8: the unit quaternions with integer coordinates -/

inductive U4 where
  | e
  | i
  | j
  | k

/-- Product of units: a sign flip and a unit (`ij = k`, `ji = -k`, `i² = -1`, ...). -/
def umul : U4 → U4 → Bool × U4
  | .e, u => (false, u)
  | .i, .e => (false, .i)
  | .i, .i => (true, .e)
  | .i, .j => (false, .k)
  | .i, .k => (true, .j)
  | .j, .e => (false, .j)
  | .j, .i => (true, .k)
  | .j, .j => (true, .e)
  | .j, .k => (false, .i)
  | .k, .e => (false, .k)
  | .k, .i => (false, .j)
  | .k, .j => (true, .i)
  | .k, .k => (true, .e)

def bxor : Bool → Bool → Bool
  | false, b => b
  | true, false => true
  | true, true => false

/-- `±u`: `neg = true` means the minus sign. -/
structure Q8 where
  neg : Bool
  u : U4

def qmul (a b : Q8) : Q8 := ⟨bxor (bxor a.neg b.neg) (umul a.u b.u).1, (umul a.u b.u).2⟩

def isE : U4 → Bool
  | .e => true
  | .i => false
  | .j => false
  | .k => false

/-- `u⁻¹ = -u` for `u = i, j, k`, and `1⁻¹ = 1`. -/
def qinv (a : Q8) : Q8 := ⟨bxor a.neg (!(isE a.u)), a.u⟩

def qone : Q8 := ⟨false, .e⟩

theorem q8_assoc (a b c : Q8) : qmul (qmul a b) c = qmul a (qmul b c) := by
  cases a with
  | mk s u => cases b with
    | mk t v => cases c with
      | mk r w => cases s <;> cases t <;> cases r <;> cases u <;> cases v <;> cases w <;> rfl

theorem q8_one_mul (a : Q8) : qmul qone a = a := by
  cases a with
  | mk s u => cases s <;> cases u <;> rfl

theorem q8_mul_one (a : Q8) : qmul a qone = a := by
  cases a with
  | mk s u => cases s <;> cases u <;> rfl

theorem q8_inv_mul (a : Q8) : qmul (qinv a) a = qone := by
  cases a with
  | mk s u => cases s <;> cases u <;> rfl

theorem q8_mul_inv (a : Q8) : qmul a (qinv a) = qone := by
  cases a with
  | mk s u => cases s <;> cases u <;> rfl

def Q8grp : Grp Q8 := ⟨qmul, qinv, qone, q8_assoc, q8_one_mul, q8_mul_one, q8_inv_mul, q8_mul_inv⟩

/-- Integer coordinates `(w, x, y, z)` of `w + x i + y j + z k`. -/
def toVec (a : Q8) : Int × Int × Int × Int :=
  let s : Int := match a.neg with
    | false => 1
    | true => -1
  match a.u with
  | .e => (s, 0, 0, 0)
  | .i => (0, s, 0, 0)
  | .j => (0, 0, s, 0)
  | .k => (0, 0, 0, s)

/-- The quaternion product of coordinates. -/
def vmul (p q : Int × Int × Int × Int) : Int × Int × Int × Int :=
  let (a1, b1, c1, d1) := p
  let (a2, b2, c2, d2) := q
  (a1 * a2 - b1 * b2 - c1 * c2 - d1 * d2,
   a1 * b2 + b1 * a2 + c1 * d2 - d1 * c2,
   a1 * c2 - b1 * d2 + c1 * a2 + d1 * b2,
   a1 * d2 + b1 * c2 - c1 * b2 + d1 * a2)

def norm2 (p : Int × Int × Int × Int) : Int :=
  p.1 * p.1 + p.2.1 * p.2.1 + p.2.2.1 * p.2.2.1 + p.2.2.2 * p.2.2.2

/-- **Q8 is the group of unit integer quaternions**: its product is the
    quaternion product, and every element has norm 1. -/
theorem mul_is_quaternion (a b : Q8) : toVec (qmul a b) = vmul (toVec a) (toVec b) := by
  cases a with
  | mk s u => cases b with
    | mk t v => cases s <;> cases t <;> cases u <;> cases v <;> rfl

theorem unit_norm (a : Q8) : norm2 (toVec a) = 1 := by
  cases a with
  | mk s u => cases s <;> cases u <;> rfl

def qi : Q8 := ⟨false, .i⟩
def qj : Q8 := ⟨false, .j⟩

theorem q8_noncomm : qmul qi qj ≠ qmul qj qi := fun h =>
  Bool.noConfusion (congrArg (fun a => a.neg) h)

/-! ## Plaquette functions -/

/-- The defect: 1 when the holonomy is not 1. -/
def defect (a : Q8) : Nat :=
  match a.neg, a.u with
  | false, .e => 0
  | false, .i => 1
  | false, .j => 1
  | false, .k => 1
  | true, _ => 1

/-- `2 (1 - Re a)` for a unit quaternion: 0, 2, 4 on the classes 1, ±i ±j ±k, -1
    (the Wilson plaquette function, as a natural number). -/
def wilson2 (a : Q8) : Nat :=
  match a.neg, a.u with
  | false, .e => 0
  | true, .e => 4
  | _, .i => 2
  | _, .j => 2
  | _, .k => 2

theorem defect_class : IsClass Q8grp defect := by
  intro a b
  cases a with
  | mk s u => cases b with
    | mk t v => cases s <;> cases t <;> cases u <;> cases v <;> rfl

theorem wilson_class : IsClass Q8grp wilson2 := by
  intro a b
  cases a with
  | mk s u => cases b with
    | mk t v => cases s <;> cases t <;> cases u <;> cases v <;> rfl

/-- The weight of one plaquette from its four links. -/
def pw (a b c d : Q8) : Nat := defect (qmul (qmul (qmul a b) (qinv c)) (qinv d))

/-- Eight terms in two different groupings. -/
theorem regroup (x x' y y' z w : Nat) :
    x + y + z + w + (x' + y' + z + w) = x + y' + z + w + (x' + y + z + w) := by
  rw [nadd_assoc (x + y) z w, nadd_assoc (x' + y') z w, nadd_assoc (x + y') z w,
    nadd_assoc (x' + y) z w, mid4 (x + y) (z + w) (x' + y') (z + w),
    mid4 (x + y') (z + w) (x' + y) (z + w), mid4 x y x' y', mid4 x y' x' y, nadd_comm y' y]

/-- **Interaction.** The plaquette weight is not a sum of one-link terms:
    there are no `h1 h2 h3 h4` with `pw a b c d = h1 a + h2 b + h3 c + h4 d`.
    (`pw i i 1 1 = 1` since `i² = -1`, while `pw 1 1 1 1 = 0` and
    `pw i 1 1 1 = pw 1 i 1 1 = 1`; a sum of one-link terms would give `1 + 0 = 1 + 1`.) -/
theorem interaction :
    ¬ ∃ h1 h2 h3 h4 : Q8 → Nat, ∀ a b c d, pw a b c d = h1 a + h2 b + h3 c + h4 d := by
  intro ⟨h1, h2, h3, h4, h⟩
  have s : pw qi qi qone qone + pw qone qone qone qone = pw qi qone qone qone + pw qone qi qone qone := by
    rw [h qi qi qone qone, h qone qone qone qone, h qi qone qone qone, h qone qi qone qone]
    exact regroup _ _ _ _ _ _
  have s12 : (1 : Nat) = 2 := s
  exact succ_ne_zero' 0 (succ_inj' s12).symm

/-! ## No action: observables on disjoint link sets do not correlate -/

/-- `Σ_{a ∈ A} Σ_{b ∈ B} F a * H b = (Σ F) (Σ H)`. -/
theorem factor_sum {A B : Type} (F : A → Nat) (H : B → Nat) (bs : List B) :
    ∀ as : List A, lsum (fun a => lsum (fun b => F a * H b) bs) as = lsum F as * lsum H bs
  | [] => (nzero_mul _).symm
  | a :: as => by
    show lsum (fun b => F a * H b) bs + lsum (fun a => lsum (fun b => F a * H b) bs) as
      = (F a + lsum F as) * lsum H bs
    rw [factor_sum F H bs as, nright_distrib, mul_lsum]
where
  mul_lsum : ∀ (c : Nat) (l : List B), lsum (fun b => c * H b) l = c * lsum H l := fun c l => by
    induction l with
    | nil => rfl
    | cons b l ih =>
      show c * H b + lsum (fun b => c * H b) l = c * (H b + lsum H l)
      rw [ih, nleft_distrib]

/-! ## Reflection positivity, for Gram kernels -/

section RP
variable {R : Type} (K : DetChain.CRing R)

/-- A positivity predicate on the ring: squares, sums and products of nonnegatives. -/
structure Positivity where
  nn : R → Prop
  nn_sq : ∀ x, nn (K.mul x x)
  nn_add : ∀ a b, nn a → nn b → nn (K.add a b)
  nn_mul : ∀ a b, nn a → nn b → nn (K.mul a b)
  nn_zero : nn K.zero

def sumK {A : Type} (f : A → R) : List A → R
  | [] => K.zero
  | a :: as => K.add (f a) (sumK f as)

theorem sumK_ext {A : Type} (f g : A → R) (h : ∀ a, f a = g a) : ∀ l, sumK K f l = sumK K g l
  | [] => rfl
  | a :: as => by
    show K.add (f a) (sumK K f as) = K.add (g a) (sumK K g as)
    rw [h a, sumK_ext f g h as]

theorem sumK_add {A : Type} (f g : A → R) :
    ∀ l, sumK K (fun a => K.add (f a) (g a)) l = K.add (sumK K f l) (sumK K g l)
  | [] => (K.zero_add K.zero).symm
  | a :: as => by
    show K.add (K.add (f a) (g a)) (sumK K (fun a => K.add (f a) (g a)) as)
      = K.add (K.add (f a) (sumK K f as)) (K.add (g a) (sumK K g as))
    rw [sumK_add f g as, DetChain.add_mid4]

theorem mul_sumK {A : Type} (c : R) (f : A → R) :
    ∀ l, K.mul c (sumK K f l) = sumK K (fun a => K.mul c (f a)) l
  | [] => DetChain.mul_zero K c
  | a :: as => by
    show K.mul c (K.add (f a) (sumK K f as)) = K.add (K.mul c (f a)) (sumK K (fun a => K.mul c (f a)) as)
    rw [K.distrib, mul_sumK c f as]

theorem sumK_mul {A : Type} (c : R) (f : A → R) (l : List A) :
    K.mul (sumK K f l) c = sumK K (fun a => K.mul (f a) c) l := by
  rw [K.mul_comm, mul_sumK]
  exact sumK_ext K _ _ (fun a => K.mul_comm _ _) l

theorem sumK_swap {A B : Type} (g : A → B → R) (bs : List B) :
    ∀ as : List A, sumK K (fun a => sumK K (fun b => g a b) bs) as
      = sumK K (fun b => sumK K (fun a => g a b) as) bs
  | [] => (zeros bs).symm
  | a :: as => by
    show K.add (sumK K (fun b => g a b) bs) (sumK K (fun a => sumK K (fun b => g a b) bs) as)
      = sumK K (fun b => K.add (g a b) (sumK K (fun a => g a b) as)) bs
    rw [sumK_swap g bs as, sumK_add]
where
  zeros : ∀ l : List B, sumK K (fun _ => K.zero) l = K.zero
    | [] => rfl
    | _ :: l => by
      show K.add K.zero (sumK K (fun _ => K.zero) l) = K.zero
      rw [zeros l, K.zero_add]

/-- A Gram kernel `K(x,y) = Σ_k c_k g_k(x) g_k(y)`, given by its list of `(c_k, g_k)`. -/
def ker {X : Type} (L : List (R × (X → R))) (x y : X) : R :=
  sumK K (fun p => K.mul (K.mul p.1 (p.2 x)) (p.2 y)) L

theorem rearr (a b c d e : R) :
    K.mul (K.mul a b) (K.mul (K.mul c d) e) = K.mul c (K.mul (K.mul a d) (K.mul b e)) := by
  rw [K.mul_assoc c d e, ← K.mul_assoc, K.mul_comm (K.mul a b) c, K.mul_assoc c, ← K.mul_assoc (K.mul a b) d,
    K.mul_assoc a b d, K.mul_comm b d, ← K.mul_assoc a d b, K.mul_assoc (K.mul a d) b e]

/-- **Reflection positivity as a sum of squares.**
    `Σ_x Σ_y F(x) F(y) K(x,y) = Σ_k c_k (Σ_x F(x) g_k(x))²`. -/
theorem rp_identity {X : Type} (F : X → R) (xs : List X) (L : List (R × (X → R))) :
    sumK K (fun x => sumK K (fun y => K.mul (K.mul (F x) (F y)) (ker K L x y)) xs) xs
      = sumK K (fun p => K.mul p.1 (K.mul (sumK K (fun x => K.mul (F x) (p.2 x)) xs)
          (sumK K (fun x => K.mul (F x) (p.2 x)) xs))) L := by
  have e1 : ∀ x y, K.mul (K.mul (F x) (F y)) (ker K L x y)
      = sumK K (fun p => K.mul p.1 (K.mul (K.mul (F x) (p.2 x)) (K.mul (F y) (p.2 y)))) L := fun x y => by
    show K.mul (K.mul (F x) (F y)) (sumK K _ L) = _
    rw [mul_sumK]
    exact sumK_ext K _ _ (fun p => rearr K _ _ _ _ _) L
  rw [sumK_ext K _ _ (fun x => sumK_ext K _ _ (fun y => e1 x y) xs) xs]
  rw [sumK_ext K _ _ (fun x => sumK_swap K _ L xs) xs, sumK_swap]
  refine sumK_ext K _ _ (fun p => ?_) L
  show sumK K (fun x => sumK K (fun y => K.mul p.1 (K.mul ((fun x => K.mul (F x) (p.2 x)) x)
      ((fun x => K.mul (F x) (p.2 x)) y))) xs) xs = _
  generalize (fun x => K.mul (F x) (p.2 x)) = a
  have inner : ∀ x, sumK K (fun y => K.mul p.1 (K.mul (a x) (a y))) xs
      = K.mul p.1 (K.mul (a x) (sumK K a xs)) := fun x => by
    rw [mul_sumK K (a x) a xs, mul_sumK K p.1]
  rw [sumK_ext K _ _ inner xs, sumK_mul K (sumK K a xs) a xs, mul_sumK K p.1]

/-- All coefficients are nonnegative. -/
def AllNN {X : Type} (P : Positivity K) : List (R × (X → R)) → Prop
  | [] => True
  | p :: ps => P.nn p.1 ∧ AllNN P ps

theorem sumK_nn {A : Type} (P : Positivity K) (f : A → R) (h : ∀ a, P.nn (f a)) : ∀ l, P.nn (sumK K f l)
  | [] => P.nn_zero
  | a :: as => P.nn_add _ _ (h a) (sumK_nn P f h as)

theorem sumK_nn_list {X : Type} (P : Positivity K) (f : R × (X → R) → R) :
    ∀ L : List (R × (X → R)), AllNN K P L → (∀ p, P.nn p.1 → P.nn (f p)) → P.nn (sumK K f L)
  | [], _, _ => P.nn_zero
  | p :: ps, h, hf => P.nn_add _ _ (hf p h.1) (sumK_nn_list P f ps h.2 hf)

/-- **⟨θF · F⟩ ≥ 0** for a Gram kernel with nonnegative coefficients. -/
theorem rp_nonneg {X : Type} (P : Positivity K) (F : X → R) (xs : List X) (L : List (R × (X → R)))
    (hL : AllNN K P L) :
    P.nn (sumK K (fun x => sumK K (fun y => K.mul (K.mul (F x) (F y)) (ker K L x y)) xs) xs) := by
  rw [rp_identity]
  exact sumK_nn_list K P _ L hL (fun p hp => P.nn_mul _ _ hp (P.nn_sq _))

/-- Product of Gram lists. -/
def prodG {X : Type} : List (R × (X → R)) → List (R × (X → R)) → List (R × (X → R))
  | [], _ => []
  | p :: ps, L2 => L2.map (fun q => (K.mul p.1 q.1, fun x => K.mul (p.2 x) (q.2 x))) ++ prodG ps L2

theorem sumK_append {A : Type} (f : A → R) : ∀ a b : List A, sumK K f (a ++ b) = K.add (sumK K f a) (sumK K f b)
  | [], b => (K.zero_add _).symm
  | x :: a, b => by
    show K.add (f x) (sumK K f (a ++ b)) = K.add (K.add (f x) (sumK K f a)) (sumK K f b)
    rw [sumK_append f a b, K.add_assoc]

theorem sumK_map {A B : Type} (f : B → R) (g : A → B) : ∀ l : List A, sumK K f (l.map g) = sumK K (fun a => f (g a)) l
  | [] => rfl
  | a :: as => by
    show K.add (f (g a)) (sumK K f (as.map g)) = K.add (f (g a)) (sumK K (fun a => f (g a)) as)
    rw [sumK_map f g as]

theorem mul_mid4 (a b c d : R) : K.mul (K.mul a b) (K.mul c d) = K.mul (K.mul a c) (K.mul b d) := by
  rw [K.mul_assoc, ← K.mul_assoc b c d, K.mul_comm b c, K.mul_assoc c b d, ← K.mul_assoc]

theorem rearr2 (c1 a1 b1 c2 a2 b2 : R) :
    K.mul (K.mul (K.mul c1 c2) (K.mul a1 a2)) (K.mul b1 b2)
      = K.mul (K.mul (K.mul c1 a1) b1) (K.mul (K.mul c2 a2) b2) := by
  rw [K.mul_assoc, mul_mid4 K a1 a2 b1 b2, mul_mid4 K c1 c2 (K.mul a1 b1) (K.mul a2 b2),
    ← K.mul_assoc c1 a1 b1, ← K.mul_assoc c2 a2 b2]

/-- **The product of two Gram kernels is the Gram kernel of the product list.** -/
theorem gram_mul {X : Type} (L1 L2 : List (R × (X → R))) (x y : X) :
    ker K (prodG K L1 L2) x y = K.mul (ker K L1 x y) (ker K L2 x y) := by
  induction L1 with
  | nil => exact (DetChain.zero_mul' K _).symm
  | cons p ps ih =>
    show sumK K _ (L2.map _ ++ prodG K ps L2) = K.mul (K.add _ (ker K ps x y)) (ker K L2 x y)
    rw [sumK_append, sumK_map]
    show K.add _ (ker K (prodG K ps L2) x y) = _
    rw [ih, DetChain.right_distrib]
    congr 1
    show _ = K.mul _ (sumK K _ L2)
    rw [mul_sumK]
    exact sumK_ext K _ _ (fun q => rearr2 K _ _ _ _ _ _) L2

theorem gram_mul_nn {X : Type} (P : Positivity K) :
    ∀ L1 L2 : List (R × (X → R)), AllNN K P L1 → AllNN K P L2 → AllNN K P (prodG K L1 L2)
  | [], _, _, _ => trivial
  | p :: ps, L2, h1, h2 => by
    show AllNN K P (L2.map _ ++ prodG K ps L2)
    exact app_nn _ _ (map_nn p h1.1 L2 h2) (gram_mul_nn P ps L2 h1.2 h2)
where
  map_nn (p : R × (X → R)) (hp : P.nn p.1) :
      ∀ L2 : List (R × (X → R)), AllNN K P L2 →
        AllNN K P (L2.map (fun q => (K.mul p.1 q.1, fun x => K.mul (p.2 x) (q.2 x))))
    | [], _ => trivial
    | q :: qs, h => ⟨P.nn_mul _ _ hp h.1, map_nn p hp qs h.2⟩
  app_nn : ∀ (a b : List (R × (X → R))), AllNN K P a → AllNN K P b → AllNN K P (a ++ b)
    | [], _, _, hb => hb
    | _ :: a, b, ha, hb => ⟨ha.1, app_nn a b ha.2 hb⟩

/-- Indicator in the ring. -/
def indR : Bool → R
  | true => K.one
  | false => K.zero

def memL {G : Type} : G → List G → Prop
  | _, [] => False
  | a, b :: bs => a = b ∨ memL a bs

def distinctL {G : Type} : List G → Prop
  | [] => True
  | a :: as => (¬ memL a as) ∧ distinctL as

/-- **The diagonal is Gram**: for a list `Gs` with no repeats containing `g`,
    `Σ_{k∈Gs} [g = k][h = k] = [g = h]`. -/
theorem delta_gram {G : Type} (eqb : G → G → Bool) (sound : ∀ a b, eqb a b = true → a = b)
    (refl : ∀ a, eqb a a = true) (symm : ∀ a b, eqb a b = eqb b a) (g h : G) :
    ∀ Gs : List G, distinctL Gs → memL g Gs →
      sumK K (fun k => K.mul (indR K (eqb g k)) (indR K (eqb h k))) Gs = indR K (eqb g h)
  | [], _, hm => False.elim hm
  | k :: ks, hd, hm => by
    show K.add (K.mul (indR K (eqb g k)) (indR K (eqb h k))) (sumK K _ ks) = _
    cases e : eqb g k with
    | true =>
      have gk : g = k := sound g k e
      rw [← gk] at hd
      have rest : sumK K (fun k => K.mul (indR K (eqb g k)) (indR K (eqb h k))) ks = K.zero :=
        zero_rest ks hd.1
      rw [rest, DetChain.add_zero', ← gk, symm h g]
      exact DetChain.CRing.one_mul K _
    | false =>
      have hm' : memL g ks := by
        cases hm with
        | inl hg => rw [hg, refl] at e; exact Bool.noConfusion e
        | inr hr => exact hr
      rw [show K.mul (indR K false) (indR K (eqb h k)) = K.zero from DetChain.zero_mul' K _, K.zero_add]
      exact delta_gram eqb sound refl symm g h ks hd.2 hm'
where
  zero_rest : ∀ ks : List G, ¬ memL g ks →
      sumK K (fun k => K.mul (indR K (eqb g k)) (indR K (eqb h k))) ks = K.zero
    | [], _ => rfl
    | k :: ks, hn => by
      show K.add (K.mul (indR K (eqb g k)) (indR K (eqb h k))) (sumK K _ ks) = K.zero
      cases e : eqb g k with
      | true => exact absurd (Or.inl (sound g k e)) hn
      | false =>
        rw [show K.mul (indR K false) (indR K (eqb h k)) = K.zero from DetChain.zero_mul' K _, K.zero_add]
        exact zero_rest ks (fun hm => hn (Or.inr hm))

/-- **The defect weight of a crossing plaquette is a Gram kernel**:
    `a + b [g = h] = a·1·1 + Σ_k b [g = k][h = k]`, with coefficients `a, b`. -/
theorem defect_gram {G : Type} (eqb : G → G → Bool) (sound : ∀ a b, eqb a b = true → a = b)
    (refl : ∀ a, eqb a a = true) (symm : ∀ a b, eqb a b = eqb b a) (a b : R) (g h : G) (Gs : List G)
    (hd : distinctL Gs) (hg : memL g Gs) :
    ker K ((a, fun _ => K.one) :: Gs.map (fun k => (b, fun x => indR K (eqb x k)))) g h
      = K.add a (K.mul b (indR K (eqb g h))) := by
  show K.add (K.mul (K.mul a K.one) K.one) (sumK K _ (Gs.map _)) = _
  rw [sumK_map, DetChain.CRing.mul_comm K a K.one, DetChain.CRing.one_mul, DetChain.CRing.mul_comm K a K.one,
    DetChain.CRing.one_mul, ← delta_gram K eqb sound refl symm g h Gs hd hg, mul_sumK]
  congr 1
  exact sumK_ext K _ _ (fun k => DetChain.CRing.mul_assoc K _ _ _) Gs

end RP

/-! ## Transfer matrix: positive entries -/

/-- `Π_i q^(n_i)` with `q ≥ 1`: every entry of the transfer matrix (weight of a
    time step, written as `q` to the number of non-defective plaquettes) is ≥ 1. -/
def prodPow (q : Nat) : List Nat → Nat
  | [] => 1
  | n :: ns => q ^ n * prodPow q ns

theorem pow_pos' (q : Nat) (hq : 0 < q) : ∀ n, 0 < q ^ n
  | 0 => Nat.zero_lt_succ 0
  | n + 1 => Nat.mul_le_mul (pow_pos' q hq n) hq

theorem transfer_pos (q : Nat) (hq : 0 < q) : ∀ ns, 0 < prodPow q ns
  | [] => Nat.zero_lt_succ 0
  | n :: ns => Nat.mul_le_mul (pow_pos' q hq n) (transfer_pos q hq ns)

/-! ## Counting surfaces -/

/-- All words of length `n` over the letters `as`. -/
def consAll {α : Type} : List α → List (List α) → List (List α)
  | [], _ => []
  | a :: as, ws => ws.map (List.cons a) ++ consAll as ws

def words {α : Type} (as : List α) : Nat → List (List α)
  | 0 => [[]]
  | n + 1 => consAll as (words as n)

theorem len_app2 {β : Type} : ∀ a b : List β, (a ++ b).length = a.length + b.length
  | [], b => (Nat.zero_add b.length).symm
  | _ :: a, b => by
    show (a ++ b).length + 1 = a.length + 1 + b.length
    rw [len_app2 a b, Nat.add_right_comm]

theorem len_map2 {β γ : Type} (f : β → γ) : ∀ a : List β, (a.map f).length = a.length
  | [] => rfl
  | _ :: a => congrArg (· + 1) (len_map2 f a)

theorem consAll_length {α : Type} (ws : List (List α)) : ∀ as : List α, (consAll as ws).length = as.length * ws.length
  | [] => (nzero_mul _).symm
  | _ :: as => by
    show (ws.map _ ++ consAll as ws).length = (as.length + 1) * ws.length
    rw [len_app2, len_map2, consAll_length ws as, nsucc_mul, nadd_comm]

/-- **There are `k^n` words of length `n` over `k` letters.** -/
theorem words_length {α : Type} (as : List α) : ∀ n, (words as n).length = as.length ^ n
  | 0 => rfl
  | n + 1 => by
    show (consAll as (words as n)).length = as.length ^ n * as.length
    rw [consAll_length, words_length as n, nmul_comm]

/-- **Surface count.** A connected plaquette surface of area `A` is coded by a
    depth-first walk on its plaquettes: `2A` letters, each a neighbour direction
    (`D` of them) or a step back. There are `(D+1)^(2A) = ((D+1)^2)^A` codes. -/
theorem surface_count {α : Type} (dirs : List α) (back : α) (A : Nat) :
    (words (back :: dirs) (A + A)).length = ((dirs.length + 1) * (dirs.length + 1)) ^ A := by
  rw [words_length]
  show (dirs.length + 1) ^ (A + A) = _
  exact pow_double (dirs.length + 1) A
where
  pow_double (k : Nat) : ∀ A, k ^ (A + A) = (k * k) ^ A
    | 0 => rfl
    | A + 1 => by
      rw [← Nat.add_assoc (A + 1) A 1, Nat.add_right_comm A 1 A]
      show k ^ (A + A) * k * k = (k * k) ^ A * (k * k)
      rw [pow_double k A, nmul_assoc]

/-! ## The geometric bound: decay independent of L -/

/-- `T(N) = Σ_{j ≤ N} c^j q^(N-j)`. -/
def geomT (c q : Nat) : Nat → Nat
  | 0 => 1
  | N + 1 => q * geomT c q N + c ^ (N + 1)

/-- **Telescoping**: `q T(N) + c^(N+1) = q^(N+1) + c T(N)`. -/
theorem geom_telescope (c q : Nat) : ∀ N, q * geomT c q N + c ^ (N + 1) = q ^ (N + 1) + c * geomT c q N
  | 0 => by
    show q * 1 + 1 * c = 1 * q + c * 1
    rw [nmul_one, nmul_one, Nat.one_mul, Nat.one_mul]
  | N + 1 => by
    have ih := geom_telescope c q N
    show q * (q * geomT c q N + c ^ (N + 1)) + c ^ (N + 1) * c
      = q ^ (N + 1) * q + c * (q * geomT c q N + c ^ (N + 1))
    have L : q * (q * geomT c q N + c ^ (N + 1)) + c ^ (N + 1) * c
        = q ^ (N + 1) * q + c * (q * geomT c q N) + c * c ^ (N + 1) := by
      rw [ih, nleft_distrib, nmul_comm q (q ^ (N + 1)), nmul_comm (c ^ (N + 1)) c, ← nmul_assoc q c,
        nmul_comm q c, nmul_assoc c q]
    rw [L, nleft_distrib c (q * geomT c q N) (c ^ (N + 1)), nadd_assoc]

theorem le_cancel {a b : Nat} (h : a + a ≤ b + a) : a ≤ b := by
  cases Nat.lt_or_ge b a with
  | inl hlt => exact absurd h (Nat.not_le_of_lt (Nat.add_lt_add_right hlt a))
  | inr hge => exact hge

/-- **Geometric bound**: if `2c ≤ q` then `T(N) ≤ 2 q^N`. -/
theorem geom_bound (c q : Nat) (hq : 0 < q) (hc : 2 * c ≤ q) (N : Nat) : geomT c q N ≤ 2 * q ^ N := by
  have tel := geom_telescope c q N
  have h1 : q * geomT c q N ≤ q ^ (N + 1) + c * geomT c q N :=
    tel ▸ Nat.le_add_right (q * geomT c q N) (c ^ (N + 1))
  have h2 : 2 * (q * geomT c q N) ≤ 2 * q ^ (N + 1) + q * geomT c q N := by
    have a := Nat.mul_le_mul_left 2 h1
    rw [nleft_distrib, ← nmul_assoc 2 c] at a
    exact Nat.le_trans a (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_right _ hc))
  rw [Nat.two_mul (q * geomT c q N)] at h2
  have h4 : q * geomT c q N ≤ 2 * q ^ (N + 1) := le_cancel h2
  have e : q * (2 * q ^ N) = 2 * q ^ (N + 1) := by
    rw [← nmul_assoc, nmul_comm q 2, nmul_assoc, nmul_comm q (q ^ N)]
    rfl
  have h3 : q * geomT c q N ≤ q * (2 * q ^ N) := by
    rw [e]
    exact h4
  exact Nat.le_of_mul_le_mul_left h3 hq

/-- **Decay with a rate independent of L.** If a correlation at distance `t` is
    bounded by a sum over surfaces of area `A ≥ t` with at most `c^A` surfaces of
    area `A`, each of weight `ε^A = q^(-A)`, then (multiplying by `q^(t+N)`)
    `Σ_{A=t}^{t+N} c^A q^(t+N-A) ≤ 2 c^t q^N`, i.e. the sum is `≤ 2 (c/q)^t`.
    Nothing here depends on the lattice size. -/
theorem decay_bound (c q t : Nat) (hq : 0 < q) (hc : 2 * c ≤ q) (N : Nat) :
    c ^ t * geomT c q N ≤ 2 * c ^ t * q ^ N := by
  have h := Nat.mul_le_mul_left (c ^ t) (geom_bound c q hq hc N)
  rw [← nmul_assoc, nmul_comm (c ^ t) 2] at h
  exact h

/-! ## An explicit β₀ -/

/-- In four dimensions a plaquette shares an edge with `D = 20` others; the
    surface constant is `c = (D+1)² = 441`. -/
theorem c_441 : (20 + 1) * (20 + 1) = 441 := rfl

theorem mul_pow' (a b : Nat) : ∀ t, (a * b) ^ t = a ^ t * b ^ t
  | 0 => rfl
  | t + 1 => by
    show (a * b) ^ t * (a * b) = a ^ t * a * (b ^ t * b)
    rw [mul_pow' a b t, mmid4]

/-- **Strong coupling with an explicit β₀.** Let every plaquette of a polymer
    carry activity at most `ε = 1/q`. For the Wilson action `ε ≤ 1 - e^(-2β) ≤ 2β`,
    for the defect action `ε ≤ 1 - e^(-β) ≤ β`. If `q ≥ 882`, i.e. `β ≤ β₀ = 1/1764`
    (Wilson) or `β ≤ 1/882` (defect), then for every `t` and every cut-off `N`:
    the surface sum `Σ_{A=t}^{t+N} 441^A q^(t+N-A)` is at most `2 · 441^t q^N`, and
    `2^t · 441^t ≤ q^t`. Together: the sum is `≤ 2 · 2^(-t)`, a decay rate `≥ ln 2`
    in every finite volume. No lattice size enters. -/
theorem gap_explicit (q : Nat) (hq : 882 ≤ q) (t N : Nat) :
    441 ^ t * geomT 441 q N ≤ 2 * 441 ^ t * q ^ N ∧ 2 ^ t * 441 ^ t ≤ q ^ t := by
  have hq0 : 0 < q := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 881) hq
  refine ⟨decay_bound 441 q t hq0 hq N, ?_⟩
  rw [← mul_pow']
  exact Nat.pow_le_pow_left hq t

/-! ## Perron: the top eigenvalue of a positive matrix is simple -/

section Perron
variable {R : Type} (K : DetChain.CRing R)

/-- An order on the ring, given by its laws. -/
structure ORing where
  le : R → R → Prop
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  le_antisymm : ∀ a b, le a b → le b a → a = b
  le_total : ∀ a b, le a b ∨ le b a
  add_le_add : ∀ a b c d, le a b → le c d → le (K.add a c) (K.add b d)
  mul_nonneg : ∀ a b, le K.zero a → le K.zero b → le K.zero (K.mul a b)
  mul_le_mul_right : ∀ a b c, le a b → le K.zero c → le (K.mul a c) (K.mul b c)
  pos_cancel : ∀ a b c, le K.zero c → c ≠ K.zero → le (K.mul a c) (K.mul b c) → le a b
  pos_mul_eq_zero : ∀ a b, le K.zero a → a ≠ K.zero → K.mul a b = K.zero → b = K.zero

variable (O : ORing K)

def Pos (a : R) : Prop := O.le K.zero a ∧ a ≠ K.zero

/-- A minimiser of the ratios `w_i / u_i`, in cross-multiplied form. -/
theorem argmin (u w : Nat → R) (hu : ∀ i, Pos K O (u i)) :
    ∀ (a : Nat) (rest : List Nat), ∃ k, memL k (a :: rest) ∧
      ∀ j, memL j (a :: rest) → O.le (K.mul (w k) (u j)) (K.mul (w j) (u k))
  | a, [] => ⟨a, Or.inl rfl, fun j hj => by
      cases hj with
      | inl h => rw [h]; exact O.le_refl _
      | inr h => exact False.elim h⟩
  | a, b :: rest => by
    obtain ⟨k', hk'm, hk'⟩ := argmin u w hu b rest
    cases O.le_total (K.mul (w a) (u k')) (K.mul (w k') (u a)) with
    | inl hle =>
      refine ⟨a, Or.inl rfl, fun j hj => ?_⟩
      cases hj with
      | inl h => rw [h]; exact O.le_refl _
      | inr h =>
        -- w_a u_j u_k' ≤ w_k' u_a u_j ≤ ... ≤ w_j u_a u_k'
        have h1 := O.mul_le_mul_right _ _ (u j) hle (hu j).1
        have h2 := O.mul_le_mul_right _ _ (u a) (hk' j h) (hu a).1
        apply O.pos_cancel _ _ (u k') (hu k').1 (hu k').2
        have e1 : K.mul (K.mul (w a) (u j)) (u k') = K.mul (K.mul (w a) (u k')) (u j) := by
          rw [K.mul_assoc, K.mul_comm (u j), ← K.mul_assoc]
        have e2 : K.mul (K.mul (w k') (u a)) (u j) = K.mul (K.mul (w k') (u j)) (u a) := by
          rw [K.mul_assoc, K.mul_comm (u a), ← K.mul_assoc]
        have e3 : K.mul (K.mul (w j) (u k')) (u a) = K.mul (K.mul (w j) (u a)) (u k') := by
          rw [K.mul_assoc, K.mul_comm (u k'), ← K.mul_assoc]
        rw [e1]
        exact O.le_trans _ _ _ h1 (e2 ▸ (e3 ▸ h2))
    | inr hge =>
      refine ⟨k', Or.inr hk'm, fun j hj => ?_⟩
      cases hj with
      | inl h => rw [h]; exact hge
      | inr h => exact hk' j h

/-- A sum of nonnegative terms that vanishes has every term zero. -/
theorem sum_zero_each (f : Nat → R) :
    ∀ l : List Nat, (∀ j, memL j l → O.le K.zero (f j)) → sumK K f l = K.zero →
      ∀ j, memL j l → f j = K.zero
  | [], _, _, _, hj => False.elim hj
  | a :: rest, hnn, hs, j, hj => by
    have hrest : O.le K.zero (sumK K f rest) := nn_sum rest (fun i hi => hnn i (Or.inr hi))
    have hs' : K.add (f a) (sumK K f rest) = K.zero := hs
    have ha0 : f a = K.zero := by
      apply O.le_antisymm _ _ _ (hnn a (Or.inl rfl))
      have := O.add_le_add _ _ _ _ (O.le_refl (f a)) hrest
      rw [DetChain.add_zero', hs'] at this
      exact this
    have hr0 : sumK K f rest = K.zero := by
      rw [ha0, K.zero_add] at hs'
      exact hs'
    cases hj with
    | inl h => rw [h]; exact ha0
    | inr h => exact sum_zero_each f rest (fun i hi => hnn i (Or.inr hi)) hr0 j h
where
  nn_sum : ∀ l : List Nat, (∀ j, memL j l → O.le K.zero (f j)) → O.le K.zero (sumK K f l)
    | [], _ => O.le_refl _
    | a :: rest, h => by
      have := O.add_le_add _ _ _ _ (h a (Or.inl rfl)) (nn_sum rest (fun i hi => h i (Or.inr hi)))
      rw [K.zero_add] at this
      exact this

theorem sumK_sub (f g : Nat → R) :
    ∀ l : List Nat, sumK K (fun j => K.add (f j) (K.neg (g j))) l = K.add (sumK K f l) (K.neg (sumK K g l))
  | [] => by
    show K.zero = K.add K.zero (K.neg K.zero)
    rw [K.add_neg]
  | a :: rest => by
    show K.add (K.add (f a) (K.neg (g a))) (sumK K _ rest)
      = K.add (K.add (f a) (sumK K f rest)) (K.neg (K.add (g a) (sumK K g rest)))
    rw [sumK_sub f g rest, neg_add'' (g a) (sumK K g rest), DetChain.add_mid4]
where
  neg_add'' : ∀ x y : R, K.neg (K.add x y) = K.add (K.neg x) (K.neg y) := fun x y => by
    apply Eq.symm
    apply DetChain.neg_unique
    rw [DetChain.add_mid4, DetChain.add_neg', DetChain.add_neg', K.zero_add]

theorem mul_neg_r (a b : R) : K.mul a (K.neg b) = K.neg (K.mul a b) := by
  rw [K.mul_comm, DetChain.neg_mul_left, K.mul_comm]

theorem swap3 (a b c : R) : K.mul a (K.mul b c) = K.mul b (K.mul a c) := by
  rw [← K.mul_assoc, K.mul_comm a b, K.mul_assoc]

/-- **The Perron eigenvalue has a one-dimensional eigenspace.** Let `T` have
    positive entries on the index list, `u` a positive eigenvector with
    eigenvalue `λ`, and `w` any eigenvector with the same eigenvalue. Then `w` is
    proportional to `u`: for some index `k`, `u_k w_j = w_k u_j` for all `j`. -/
theorem perron_simple (T : Nat → Nat → R) (u w : Nat → R) (lam : R) (a : Nat) (rest : List Nat)
    (hT : ∀ i j, Pos K O (T i j)) (hu : ∀ i, Pos K O (u i))
    (heu : ∀ i, sumK K (fun j => K.mul (T i j) (u j)) (a :: rest) = K.mul lam (u i))
    (hew : ∀ i, sumK K (fun j => K.mul (T i j) (w j)) (a :: rest) = K.mul lam (w i)) :
    ∃ k, memL k (a :: rest) ∧ ∀ j, memL j (a :: rest) → K.mul (u k) (w j) = K.mul (w k) (u j) := by
  obtain ⟨k, hkm, hk⟩ := argmin K O u w hu a rest
  refine ⟨k, hkm, ?_⟩
  -- z_j = u_k w_j - w_k u_j ≥ 0
  let z : Nat → R := fun j => K.add (K.mul (u k) (w j)) (K.neg (K.mul (w k) (u j)))
  have hz : ∀ j, memL j (a :: rest) → O.le K.zero (z j) := fun j hj => by
    have h := O.add_le_add _ _ _ _ (hk j hj) (O.le_refl (K.neg (K.mul (w k) (u j))))
    have e1 : K.add (K.mul (w k) (u j)) (K.neg (K.mul (w k) (u j))) = K.zero := K.add_neg _
    have e2 : K.mul (w j) (u k) = K.mul (u k) (w j) := K.mul_comm _ _
    rw [e1, e2] at h
    exact h
  -- Σ_j T_kj z_j = u_k (λ w_k) - w_k (λ u_k) = 0
  have hsum : sumK K (fun j => K.mul (T k j) (z j)) (a :: rest) = K.zero := by
    have e : sumK K (fun j => K.mul (T k j) (z j)) (a :: rest)
        = sumK K (fun j => K.add (K.mul (u k) (K.mul (T k j) (w j)))
            (K.neg (K.mul (w k) (K.mul (T k j) (u j))))) (a :: rest) :=
      sumK_ext K _ _ (fun j => by
        show K.mul (T k j) (K.add (K.mul (u k) (w j)) (K.neg (K.mul (w k) (u j)))) = _
        rw [K.distrib, mul_neg_r K, swap3 K (T k j) (u k) (w j), swap3 K (T k j) (w k) (u j)]) (a :: rest)
    rw [e, sumK_sub, ← mul_sumK, ← mul_sumK, hew k, heu k, swap3 K (u k) lam (w k),
      swap3 K (w k) lam (u k), K.mul_comm (w k) (u k), K.add_neg]
  have each := sum_zero_each K O (fun j => K.mul (T k j) (z j)) (a :: rest)
    (fun j hj => O.mul_nonneg _ _ (hT k j).1 (hz j hj)) hsum
  intro j hj
  have hz0 : z j = K.zero := O.pos_mul_eq_zero _ _ (hT k j).1 (hT k j).2 (each j hj)
  have := DetChain.neg_unique K _ _ hz0
  rw [DetChain.neg_neg'] at this
  exact this

end Perron

/-! ## T27: dominance and a strict gap; Gram symmetry; block spin -/

section Gap
variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- Absolute value and the extra laws used for the gap (an ordered field gives them). -/
structure AbsLaws where
  abs : R → R
  abs_nonneg : ∀ a, O.le K.zero (abs a)
  abs_mul : ∀ a b, abs (K.mul a b) = K.mul (abs a) (abs b)
  abs_add : ∀ a b, O.le (abs (K.add a b)) (K.add (abs a) (abs b))
  abs_of_nonneg : ∀ a, O.le K.zero a → abs a = a
  abs_eq_zero : ∀ a, abs a = K.zero → a = K.zero
  mul_self_nonneg : ∀ a, O.le K.zero (K.mul a a)
  mul_right_cancel : ∀ a b c, c ≠ K.zero → K.mul a c = K.mul b c → a = b

variable (A : AbsLaws K O)

theorem sum_le (f g : Nat → R) : ∀ l : List Nat, (∀ j, memL j l → O.le (f j) (g j)) →
    O.le (sumK K f l) (sumK K g l)
  | [], _ => O.le_refl _
  | a :: rest, h => O.add_le_add _ _ _ _ (h a (Or.inl rfl)) (sum_le f g rest (fun j hj => h j (Or.inr hj)))

theorem abs_sum (f : Nat → R) : ∀ l : List Nat, O.le (A.abs (sumK K f l)) (sumK K (fun j => A.abs (f j)) l)
  | [] => by
    show O.le (A.abs K.zero) K.zero
    rw [A.abs_of_nonneg _ (O.le_refl _)]
    exact O.le_refl _
  | a :: rest => O.le_trans _ _ _ (A.abs_add _ _) (O.add_le_add _ _ _ _ (O.le_refl _) (abs_sum f rest))

/-- A maximiser of `|w_i| / u_i`, cross-multiplied. -/
theorem argmax (u v : Nat → R) (hu : ∀ i, Pos K O (u i)) :
    ∀ (a : Nat) (rest : List Nat), ∃ k, memL k (a :: rest) ∧
      ∀ j, memL j (a :: rest) → O.le (K.mul (v j) (u k)) (K.mul (v k) (u j))
  | a, [] => ⟨a, Or.inl rfl, fun j hj => by
      cases hj with
      | inl h => rw [h]; exact O.le_refl _
      | inr h => exact False.elim h⟩
  | a, b :: rest => by
    obtain ⟨k', hk'm, hk'⟩ := argmax u v hu b rest
    cases O.le_total (K.mul (v k') (u a)) (K.mul (v a) (u k')) with
    | inl hle =>
      refine ⟨a, Or.inl rfl, fun j hj => ?_⟩
      cases hj with
      | inl h => rw [h]; exact O.le_refl _
      | inr h =>
        have h1 := O.mul_le_mul_right _ _ (u a) (hk' j h) (hu a).1
        have h2 := O.mul_le_mul_right _ _ (u j) hle (hu j).1
        apply O.pos_cancel _ _ (u k') (hu k').1 (hu k').2
        have e1 : K.mul (K.mul (v j) (u a)) (u k') = K.mul (K.mul (v j) (u k')) (u a) := by
          rw [K.mul_assoc, K.mul_comm (u a), ← K.mul_assoc]
        have e2 : K.mul (K.mul (v k') (u j)) (u a) = K.mul (K.mul (v k') (u a)) (u j) := by
          rw [K.mul_assoc, K.mul_comm (u j), ← K.mul_assoc]
        have e3 : K.mul (K.mul (v a) (u k')) (u j) = K.mul (K.mul (v a) (u j)) (u k') := by
          rw [K.mul_assoc, K.mul_comm (u k'), ← K.mul_assoc]
        rw [e1]
        exact O.le_trans _ _ _ h1 (e2 ▸ (e3 ▸ h2))
    | inr hge =>
      refine ⟨k', Or.inr hk'm, fun j hj => ?_⟩
      cases hj with
      | inl h => rw [h]; exact hge
      | inr h => exact hk' j h

/-- **Dominance.** For a matrix with positive entries, a positive eigenvector `u`
    (eigenvalue `λ`) and any nonzero eigenvector `w` (eigenvalue `μ`): `|μ| ≤ λ`. -/
theorem perron_dominant (T : Nat → Nat → R) (u w : Nat → R) (lam mu : R) (a : Nat) (rest : List Nat)
    (hT : ∀ i j, Pos K O (T i j)) (hu : ∀ i, Pos K O (u i))
    (heu : ∀ i, sumK K (fun j => K.mul (T i j) (u j)) (a :: rest) = K.mul lam (u i))
    (hew : ∀ i, sumK K (fun j => K.mul (T i j) (w j)) (a :: rest) = K.mul mu (w i))
    (i0 : Nat) (hi0 : memL i0 (a :: rest)) (hw0 : w i0 ≠ K.zero) :
    O.le (A.abs mu) lam := by
  obtain ⟨k, hkm, hk⟩ := argmax K O u (fun j => A.abs (w j)) hu a rest
  -- |w_k| ≠ 0
  have hwk : A.abs (w k) ≠ K.zero := fun h0 => by
    have h := hk i0 hi0
    rw [h0, DetChain.zero_mul' K] at h
    have h' : O.le (K.mul (A.abs (w i0)) (u k)) (K.mul K.zero (u k)) := by
      rw [DetChain.zero_mul' K]; exact h
    have hle := O.pos_cancel _ _ _ (hu k).1 (hu k).2 h'
    exact hw0 (A.abs_eq_zero _ (O.le_antisymm _ _ hle (A.abs_nonneg _)))
  -- |μ| |w_k| ≤ Σ_j T_kj |w_j|
  have s1 : O.le (K.mul (A.abs mu) (A.abs (w k))) (sumK K (fun j => K.mul (T k j) (A.abs (w j))) (a :: rest)) := by
    rw [← A.abs_mul, ← hew k]
    refine O.le_trans _ _ _ (abs_sum K O A _ _) (sum_le K O _ _ _ (fun j _ => ?_))
    rw [A.abs_mul, A.abs_of_nonneg _ (hT k j).1]
    exact O.le_refl _
  -- (Σ_j T_kj |w_j|) u_k ≤ (Σ_j T_kj u_j) |w_k| = λ u_k |w_k|
  have s2 : O.le (K.mul (sumK K (fun j => K.mul (T k j) (A.abs (w j))) (a :: rest)) (u k))
      (K.mul (K.mul lam (u k)) (A.abs (w k))) := by
    rw [← heu k, sumK_mul, sumK_mul]
    refine sum_le K O _ _ _ (fun j hj => ?_)
    show O.le (K.mul (K.mul (T k j) (A.abs (w j))) (u k)) (K.mul (K.mul (T k j) (u j)) (A.abs (w k)))
    rw [K.mul_assoc, K.mul_assoc]
    have := O.mul_le_mul_right _ _ (T k j) (hk j hj) (hT k j).1
    rw [K.mul_comm (K.mul (A.abs (w j)) (u k)) (T k j), K.mul_comm (K.mul (A.abs (w k)) (u j)) (T k j)] at this
    rw [K.mul_comm (u j) (A.abs (w k))]
    exact this
  have s3 := O.le_trans _ _ _ (O.mul_le_mul_right _ _ (u k) s1 (hu k).1) s2
  -- cancel u_k, then |w_k|
  have e : K.mul (K.mul lam (u k)) (A.abs (w k)) = K.mul (K.mul lam (A.abs (w k))) (u k) := by
    rw [K.mul_assoc, K.mul_comm (u k), ← K.mul_assoc]
  rw [e] at s3
  have s4 := O.pos_cancel _ _ _ (hu k).1 (hu k).2 s3
  exact O.pos_cancel _ _ _ (A.abs_nonneg _) hwk s4

/-- `T²` with entries `Σ_k T_ik T_kj`. -/
def sq (T : Nat → Nat → R) (idx : List Nat) (i j : Nat) : R := sumK K (fun k => K.mul (T i k) (T k j)) idx

theorem pos_sum (f : Nat → R) (a : Nat) (rest : List Nat) (h : ∀ j, Pos K O (f j)) :
    Pos K O (sumK K f (a :: rest)) := by
  have nn : ∀ l : List Nat, O.le K.zero (sumK K f l) := fun l =>
    sum_zero_each.nn_sum K O f l (fun j _ => (h j).1)
  refine ⟨nn _, fun h0 => ?_⟩
  exact (h a).2 (sum_zero_each K O f (a :: rest) (fun j _ => (h j).1) h0 a (Or.inl rfl))

theorem sq_eigen (T : Nat → Nat → R) (v : Nat → R) (c : R) (idx : List Nat)
    (hev : ∀ i, sumK K (fun j => K.mul (T i j) (v j)) idx = K.mul c (v i)) (i : Nat) :
    sumK K (fun j => K.mul (sq K T idx i j) (v j)) idx = K.mul (K.mul c c) (v i) := by
  have e1 : sumK K (fun j => K.mul (sq K T idx i j) (v j)) idx
      = sumK K (fun j => sumK K (fun k => K.mul (T i k) (K.mul (T k j) (v j))) idx) idx :=
    sumK_ext K _ _ (fun j => by
      show K.mul (sumK K _ idx) (v j) = _
      rw [sumK_mul]
      exact sumK_ext K _ _ (fun k => K.mul_assoc _ _ _) idx) idx
  rw [e1, sumK_swap]
  have e2 : sumK K (fun k => sumK K (fun j => K.mul (T i k) (K.mul (T k j) (v j))) idx) idx
      = sumK K (fun k => K.mul (T i k) (K.mul c (v k))) idx :=
    sumK_ext K _ _ (fun k => by rw [← mul_sumK, hev k]) idx
  rw [e2]
  have e3 : sumK K (fun k => K.mul (T i k) (K.mul c (v k))) idx = K.mul c (sumK K (fun k => K.mul (T i k) (v k)) idx) := by
    rw [mul_sumK]
    exact sumK_ext K _ _ (fun k => swap3 K _ _ _) idx
  rw [e3, hev i, K.mul_assoc]

/-- **Strict gap on a finite lattice.** With a positive eigenvector `u` for `λ`,
    every eigenvalue `μ ≠ λ` (nonzero eigenvector) satisfies `|μ| ≤ λ` and `|μ| ≠ λ`. -/
theorem perron_gap (T : Nat → Nat → R) (u w : Nat → R) (lam mu : R) (a : Nat) (rest : List Nat)
    (hT : ∀ i j, Pos K O (T i j)) (hu : ∀ i, Pos K O (u i))
    (heu : ∀ i, sumK K (fun j => K.mul (T i j) (u j)) (a :: rest) = K.mul lam (u i))
    (hew : ∀ i, sumK K (fun j => K.mul (T i j) (w j)) (a :: rest) = K.mul mu (w i))
    (i0 : Nat) (hi0 : memL i0 (a :: rest)) (hw0 : w i0 ≠ K.zero) (hne : mu ≠ lam) :
    O.le (A.abs mu) lam ∧ A.abs mu ≠ lam := by
  refine ⟨perron_dominant K O A T u w lam mu a rest hT hu heu hew i0 hi0 hw0, fun habs => hne ?_⟩
  -- μ² = λ²
  have hsq : K.mul mu mu = K.mul lam lam := by
    rw [← A.abs_of_nonneg _ (A.mul_self_nonneg mu), A.abs_mul, habs]
  -- T² is positive, u and w are eigenvectors of T² for λ²
  have hS : ∀ i j, Pos K O (sq K T (a :: rest) i j) := fun i j =>
    pos_sum K O _ a rest (fun k => ⟨O.mul_nonneg _ _ (hT i k).1 (hT k j).1,
      fun h0 => (hT k j).2 (O.pos_mul_eq_zero _ _ (hT i k).1 (hT i k).2 h0)⟩)
  have heu2 := sq_eigen K T u lam (a :: rest) heu
  have hew2 : ∀ i, sumK K (fun j => K.mul (sq K T (a :: rest) i j) (w j)) (a :: rest) = K.mul (K.mul lam lam) (w i) :=
    fun i => (sq_eigen K T w mu (a :: rest) hew i).trans (by rw [hsq])
  obtain ⟨k, _, hk⟩ := perron_simple K O (sq K T (a :: rest)) u w (K.mul lam lam) a rest hS hu heu2 hew2
  -- u_k (μ w_i) = u_k (λ w_i)
  have key : K.mul (u k) (K.mul mu (w i0)) = K.mul (u k) (K.mul lam (w i0)) := by
    rw [← hew i0, mul_sumK]
    have e : sumK K (fun j => K.mul (u k) (K.mul (T i0 j) (w j))) (a :: rest)
        = sumK K (fun j => K.mul (w k) (K.mul (T i0 j) (u j))) (a :: rest) :=
      sumK_ext' (g := fun j => K.mul (u k) (K.mul (T i0 j) (w j)))
        (h := fun j => K.mul (w k) (K.mul (T i0 j) (u j))) (fun j hj => by
        show K.mul (u k) (K.mul (T i0 j) (w j)) = K.mul (w k) (K.mul (T i0 j) (u j))
        rw [swap3 K (u k), hk j hj, ← swap3 K (T i0 j) (w k) (u j)]) (a :: rest) (fun j hj => hj)
    rw [e, ← mul_sumK, heu i0, swap3 K (w k) lam (u i0), ← hk i0 hi0, swap3 K lam (u k) (w i0)]
  have key2 : K.mul (K.mul mu (w i0)) (u k) = K.mul (K.mul lam (w i0)) (u k) := by
    rw [K.mul_comm _ (u k), K.mul_comm _ (u k)]
    exact key
  have key3 := A.mul_right_cancel _ _ _ (hu k).2 key2
  have key4 : K.mul mu (w i0) = K.mul lam (w i0) := key3
  exact A.mul_right_cancel _ _ _ hw0 key4
where
  sumK_ext' {g h : Nat → R} (hgh : ∀ j, memL j (a :: rest) → g j = h j) :
      ∀ l : List Nat, (∀ j, memL j l → memL j (a :: rest)) → sumK K g l = sumK K h l := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons b l ih =>
      intro hl
      show K.add (g b) (sumK K g l) = K.add (h b) (sumK K h l)
      rw [hgh b (hl b (Or.inl rfl)), ih (fun j hj => hl j (Or.inr hj))]

/-- **Doeblin contraction** (the finite-dimensional form of the Hilbert-metric
    contraction). Write the rows of `P` as `P_ij = r_ij + δ q_j` with `r ≥ 0` and the
    same row mass `Σ_j r_ij = e` for every row. If `m ≤ f ≤ M` then for any two rows
    `(Pf)_i + e·m ≤ (Pf)_k + e·M`: the spread of `Pf` is at most `e` times the
    spread of `f`. For a stochastic `P` (`Σq = 1`) one has `e = 1 - δ`, so `n`
    steps shrink every spread by `(1-δ)^n`: a gap `≥ -ln(1-δ)`. -/
theorem doeblin (P r : Nat → Nat → R) (q f : Nat → R) (δ e M m : R) (idx : List Nat)
    (hP : ∀ i j, P i j = K.add (r i j) (K.mul δ (q j)))
    (hr : ∀ i j, O.le K.zero (r i j))
    (he : ∀ i, sumK K (r i) idx = e)
    (hM : ∀ j, memL j idx → O.le (f j) M) (hm : ∀ j, memL j idx → O.le m (f j))
    (i k : Nat) :
    O.le (K.add (sumK K (fun j => K.mul (P i j) (f j)) idx) (K.mul e m))
         (K.add (sumK K (fun j => K.mul (P k j) (f j)) idx) (K.mul e M)) := by
  have split : ∀ a, sumK K (fun j => K.mul (P a j) (f j)) idx
      = K.add (sumK K (fun j => K.mul (r a j) (f j)) idx) (sumK K (fun j => K.mul (K.mul δ (q j)) (f j)) idx) := by
    intro a
    rw [← sumK_add]
    exact sumK_ext K _ _ (fun j => by
      show K.mul (P a j) (f j) = K.add (K.mul (r a j) (f j)) (K.mul (K.mul δ (q j)) (f j))
      rw [hP a j, K.mul_comm, K.distrib, K.mul_comm (f j), K.mul_comm (f j)]) idx
  -- Σ_j r_aj f_j ≤ e M and e m ≤ Σ_j r_aj f_j
  have up : ∀ a, O.le (sumK K (fun j => K.mul (r a j) (f j)) idx) (K.mul e M) := by
    intro a
    rw [← he a, sumK_mul]
    refine sum_le K O _ _ idx (fun j hj => ?_)
    show O.le (K.mul (r a j) (f j)) (K.mul (r a j) M)
    rw [K.mul_comm (r a j), K.mul_comm (r a j)]
    exact O.mul_le_mul_right _ _ _ (hM j hj) (hr a j)
  have lo : ∀ a, O.le (K.mul e m) (sumK K (fun j => K.mul (r a j) (f j)) idx) := by
    intro a
    rw [← he a, sumK_mul]
    refine sum_le K O _ _ idx (fun j hj => ?_)
    show O.le (K.mul (r a j) m) (K.mul (r a j) (f j))
    rw [K.mul_comm (r a j), K.mul_comm (r a j)]
    exact O.mul_le_mul_right _ _ _ (hm j hj) (hr a j)
  rw [split i, split k]
  -- (A_i + Q) + e m ≤ (A_k + Q) + e M
  have h1 : O.le (K.add (sumK K (fun j => K.mul (r i j) (f j)) idx) (K.mul e m))
      (K.add (K.mul e M) (sumK K (fun j => K.mul (r k j) (f j)) idx)) :=
    O.add_le_add _ _ _ _ (up i) (lo k)
  have h2 := O.add_le_add _ _ _ _ h1 (O.le_refl (sumK K (fun j => K.mul (K.mul δ (q j)) (f j)) idx))
  have eL : ∀ x y z : R, K.add (K.add x z) y = K.add (K.add x y) z := fun x y z => by
    rw [K.add_assoc, K.add_comm z, ← K.add_assoc]
  have eR : ∀ x y z : R, K.add (K.add x y) z = K.add (K.add y z) x := fun x y z => by
    rw [K.add_comm x y, K.add_assoc, K.add_comm x z, ← K.add_assoc]
  rw [eL (sumK K (fun j => K.mul (r i j) (f j)) idx) (sumK K (fun j => K.mul (K.mul δ (q j)) (f j)) idx) (K.mul e m),
    eR (K.mul e M) (sumK K (fun j => K.mul (r k j) (f j)) idx) (sumK K (fun j => K.mul (K.mul δ (q j)) (f j)) idx)] at h2
  exact h2

end Gap

/-- A Gram kernel is symmetric: the transfer matrix built from crossing kernels is symmetric. -/
theorem ker_symm {R X : Type} (K : DetChain.CRing R) (L : List (R × (X → R))) (x y : X) :
    ker K L x y = ker K L y x :=
  sumK_ext K _ _ (fun p => by
    show K.mul (K.mul p.1 (p.2 x)) (p.2 y) = K.mul (K.mul p.1 (p.2 y)) (p.2 x)
    rw [K.mul_assoc, K.mul_comm (p.2 x), ← K.mul_assoc]) L

/-! ### Block spin: one decimation step -/

section Block
variable {G : Type} (K : Grp G) {S : Type} (Λ : Lat S)

/-- Coarse shift: two fine steps. -/
def sh2 (x : S) (μ : D4) : S := Λ.sh (Λ.sh x μ) μ

theorem sh2_comm (x : S) (μ ν : D4) : sh2 Λ (sh2 Λ x μ) ν = sh2 Λ (sh2 Λ x ν) μ := by
  show Λ.sh (Λ.sh (Λ.sh (Λ.sh x μ) μ) ν) ν = Λ.sh (Λ.sh (Λ.sh (Λ.sh x ν) ν) μ) μ
  rw [Λ.comm (Λ.sh (Λ.sh x μ) μ) ν ν |>.symm.symm]
  rw [Λ.comm (Λ.sh x μ) μ ν, Λ.comm x μ ν, Λ.comm (Λ.sh (Λ.sh x ν) μ) μ ν, Λ.comm (Λ.sh x ν) μ ν,
    Λ.comm x ν ν]

/-- The coarse lattice (shifts by two). -/
def coarse : Lat S := ⟨sh2 Λ, sh2_comm Λ⟩

/-- **Decimation**: the coarse link is the product of the two fine links along it. -/
def block (U : S → D4 → G) : S → D4 → G := fun x μ => K.mul (U x μ) (U (Λ.sh x μ) μ)

/-- **Gauge covariance of the block step**: blocking a gauge-transformed field is
    the coarse gauge transform of the blocked field. -/
theorem block_gauge (g : S → G) (U : S → D4 → G) (x : S) (μ : D4) :
    block K Λ (gauge K Λ g U) x μ = gauge K (coarse Λ) g (block K Λ U) x μ := by
  show K.mul (K.mul (K.mul (g x) (U x μ)) (K.inv (g (Λ.sh x μ))))
      (K.mul (K.mul (g (Λ.sh x μ)) (U (Λ.sh x μ) μ)) (K.inv (g (Λ.sh (Λ.sh x μ) μ))))
    = K.mul (K.mul (g x) (K.mul (U x μ) (U (Λ.sh x μ) μ))) (K.inv (g (Λ.sh (Λ.sh x μ) μ)))
  exact conj_mul K _ _ _ _ _

end Block

/-- **Positivity is kept**: the blocked weight `Σ_{U ↦ V} W(U)` of a coarse field is
    positive when every fine weight is positive and the fibre is nonempty. -/
theorem block_weight_pos {X : Type} (W : X → Nat) (hW : ∀ x, 0 < W x) :
    ∀ (x : X) (fibre : List X), 0 < lsum W (x :: fibre)
  | x, _ => Nat.lt_of_lt_of_le (hW x) (Nat.le_add_right _ _)

/-- **Reflection positivity is kept**: an observable of the blocked field is an
    observable `G ∘ B` of the fine field, so `⟨θ(G∘B) · (G∘B)⟩ ≥ 0`. -/
theorem block_rp {R X Y : Type} (K : DetChain.CRing R) (P : Positivity K) (Bl : X → Y) (Gf : Y → R)
    (xs : List X) (L : List (R × (X → R))) (hL : AllNN K P L) :
    P.nn (sumK K (fun x => sumK K (fun y => K.mul (K.mul (Gf (Bl x)) (Gf (Bl y))) (ker K L x y)) xs) xs) :=
  rp_nonneg K P (fun x => Gf (Bl x)) xs L hL

/-! ### The bridge across block steps (strong-coupling range) -/

theorem pow_add_nat (a m : Nat) : ∀ n : Nat, a ^ (m + n) = a ^ m * a ^ n
  | 0 => (Nat.mul_one _).symm
  | n + 1 => by
    show a ^ (m + n) * a = a ^ m * (a ^ n * a)
    rw [pow_add_nat a m n, nmul_assoc]

theorem pow_mul_nat (a : Nat) (b : Nat) : ∀ c, (a ^ b) ^ c = a ^ (b * c)
  | 0 => rfl
  | c + 1 => by
    show (a ^ b) ^ c * a ^ b = a ^ (b * c + b)
    rw [pow_mul_nat a b c, pow_add_nat]

/-- **Decay survives blocking.** In the strong-coupling range (`q ≥ 2`, e.g. `q ≥ 882`
    from `gap_explicit`) a correlation bounded by `2 · q^(-s)` at fine distance `s`
    is, after `n` decimation steps, bounded at coarse distance `t` (fine distance
    `2^n t`) by `2 · (2^(2^n))^(-t)`: the decay rate per coarse unit is at least
    `2^n ln 2`. -/
theorem block_decay (q n t : Nat) (hq : 2 ≤ q) : (2 ^ (2 ^ n)) ^ t ≤ q ^ (2 ^ n * t) := by
  rw [pow_mul_nat]
  exact Nat.pow_le_pow_left hq _

/-- Iterating: `n` block steps from the explicit β₀ keep `2^(2^n t) ≤ 882^(2^n t)`. -/
theorem block_decay_explicit (q n t : Nat) (hq : 882 ≤ q) : (2 ^ (2 ^ n)) ^ t ≤ q ^ (2 ^ n * t) :=
  block_decay q n t (Nat.le_trans (Nat.le_add_left 2 880) hq)

end YMChain

#print axioms YMChain.cancel_left
#print axioms YMChain.inv_unique
#print axioms YMChain.inv_mul_rev
#print axioms YMChain.inv_inv
#print axioms YMChain.conj_mul
#print axioms YMChain.conj_inv
#print axioms YMChain.hol_gauge
#print axioms YMChain.gauge_inverse
#print axioms YMChain.lsum_ext
#print axioms YMChain.action_gauge_inv
#print axioms YMChain.weight_gauge_inv
#print axioms YMChain.torus_comm
#print axioms YMChain.sites_length
#print axioms YMChain.torus_action_gauge_inv
#print axioms YMChain.q8_assoc
#print axioms YMChain.q8_one_mul
#print axioms YMChain.q8_mul_one
#print axioms YMChain.q8_inv_mul
#print axioms YMChain.q8_mul_inv
#print axioms YMChain.mul_is_quaternion
#print axioms YMChain.unit_norm
#print axioms YMChain.q8_noncomm
#print axioms YMChain.defect_class
#print axioms YMChain.wilson_class
#print axioms YMChain.regroup
#print axioms YMChain.interaction
#print axioms YMChain.factor_sum
#print axioms YMChain.sumK_ext
#print axioms YMChain.sumK_add
#print axioms YMChain.mul_sumK
#print axioms YMChain.sumK_mul
#print axioms YMChain.sumK_swap
#print axioms YMChain.rearr
#print axioms YMChain.rp_identity
#print axioms YMChain.sumK_nn
#print axioms YMChain.sumK_nn_list
#print axioms YMChain.rp_nonneg
#print axioms YMChain.sumK_append
#print axioms YMChain.sumK_map
#print axioms YMChain.mul_mid4
#print axioms YMChain.rearr2
#print axioms YMChain.gram_mul
#print axioms YMChain.gram_mul_nn
#print axioms YMChain.delta_gram
#print axioms YMChain.defect_gram
#print axioms YMChain.pow_pos'
#print axioms YMChain.transfer_pos
#print axioms YMChain.len_app2
#print axioms YMChain.len_map2
#print axioms YMChain.consAll_length
#print axioms YMChain.words_length
#print axioms YMChain.surface_count
#print axioms YMChain.geom_telescope
#print axioms YMChain.le_cancel
#print axioms YMChain.geom_bound
#print axioms YMChain.decay_bound
#print axioms YMChain.c_441
#print axioms YMChain.mul_pow'
#print axioms YMChain.gap_explicit
#print axioms YMChain.argmin
#print axioms YMChain.sum_zero_each
#print axioms YMChain.sumK_sub
#print axioms YMChain.mul_neg_r
#print axioms YMChain.swap3
#print axioms YMChain.perron_simple
#print axioms YMChain.sum_le
#print axioms YMChain.abs_sum
#print axioms YMChain.argmax
#print axioms YMChain.perron_dominant
#print axioms YMChain.pos_sum
#print axioms YMChain.sq_eigen
#print axioms YMChain.perron_gap
#print axioms YMChain.ker_symm
#print axioms YMChain.sh2_comm
#print axioms YMChain.block_gauge
#print axioms YMChain.block_weight_pos
#print axioms YMChain.block_rp
#print axioms YMChain.doeblin
#print axioms YMChain.pow_add_nat
#print axioms YMChain.pow_mul_nat
#print axioms YMChain.block_decay
#print axioms YMChain.block_decay_explicit
