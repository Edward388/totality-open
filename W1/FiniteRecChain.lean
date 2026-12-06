/-
  FiniteRecChain — T31 R6: a two-sided finite model of reciprocity and functoriality.

  Both sides are finite: a finite group `G` (listed once each, `Complete`), a subgroup `H`
  (a Boolean membership test), and functions with values in any commutative ring.

  "Automorphic side": class functions on G (and on H).  "Galois side": the same functions read
  as characters.  Functoriality between H and G is induction / restriction.

    delta_sum         Σ_y [y = z] F(y) = (Σ_y [y = z]) · F(z)
    reindex           a bijection σ of G (inverse τ) leaves Σ_x F(x) unchanged
    ind_class         the induced function Ind f is a class function on G
    frobenius         ⟨Ind f, χ⟩_G = |G| · ⟨f, Res χ⟩_H  for every class function χ on G
                      (Frobenius reciprocity: transfer H → G is adjoint to restriction)

  Lean 4 core only, proofs by hand, no axioms.
-/
import W1.YMChain

namespace FiniteRecChain

open YMChain

variable {R : Type} (Rg : DetChain.CRing R) {G : Type} [DecidableEq G]

theorem ite_pos' {α : Type} {c : Prop} [d : Decidable c] (a b : α) (h : c) : @ite α c d a b = a := by
  cases d with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

theorem ite_neg' {α : Type} {c : Prop} [d : Decidable c] (a b : α) (h : ¬ c) : @ite α c d a b = b := by
  cases d with
  | isTrue hc => exact absurd hc h
  | isFalse _ => rfl

/-- `[y = z]` as a ring element. -/
def delta (y z : G) : R := if y = z then Rg.one else Rg.zero

/-- Every element of `G` occurs exactly once in `els` (ring form of "count = 1"). -/
def Complete (els : List G) : Prop := ∀ z : G, sumK Rg (fun y => delta Rg y z) els = Rg.one

theorem delta_symm (y z : G) : delta Rg y z = delta Rg (R := R) z y := by
  unfold delta
  by_cases h : y = z
  · rw [ite_pos' _ _ h, ite_pos' _ _ h.symm]
  · rw [ite_neg' _ _ h, ite_neg' _ _ (fun h' => h h'.symm)]

theorem delta_mul (F : G → R) (y z : G) : Rg.mul (delta Rg y z) (F y) = Rg.mul (delta Rg y z) (F z) := by
  unfold delta
  by_cases h : y = z
  · rw [ite_pos' _ _ h, h]
  · rw [ite_neg' _ _ h, DetChain.zero_mul', DetChain.zero_mul']

theorem delta_sum (F : G → R) (z : G) : ∀ l : List G,
    sumK Rg (fun y => Rg.mul (delta Rg y z) (F y)) l = Rg.mul (sumK Rg (fun y => delta Rg y z) l) (F z)
  | [] => (DetChain.zero_mul' Rg (F z)).symm
  | y :: l => by
    show Rg.add (Rg.mul (delta Rg y z) (F y)) (sumK Rg (fun y => Rg.mul (delta Rg y z) (F y)) l)
      = Rg.mul (Rg.add (delta Rg y z) (sumK Rg (fun y => delta Rg y z) l)) (F z)
    rw [delta_sum F z l, delta_mul Rg F y z, Rg.mul_comm (Rg.add _ _), Rg.distrib,
      Rg.mul_comm (F z), Rg.mul_comm (F z)]

theorem pick (els : List G) (hc : Complete Rg els) (F : G → R) (z : G) :
    sumK Rg (fun y => Rg.mul (delta Rg y z) (F y)) els = F z := by
  rw [delta_sum, hc z, Rg.one_mul]

/-- **Reindexing.** A bijection `σ` (inverse `τ`) of a completely listed finite set
    leaves sums unchanged. -/
theorem reindex (els : List G) (hc : Complete Rg els) (σ τ : G → G)
    (hστ : ∀ x, τ (σ x) = x) (hτσ : ∀ y, σ (τ y) = y) (F : G → R) :
    sumK Rg (fun x => F (σ x)) els = sumK Rg F els := by
  have e1 : sumK Rg (fun x => F (σ x)) els
      = sumK Rg (fun x => sumK Rg (fun y => Rg.mul (delta Rg y (σ x)) (F y)) els) els :=
    sumK_ext Rg _ _ (fun x => (pick Rg els hc F (σ x)).symm) els
  rw [e1, sumK_swap]
  refine sumK_ext Rg _ _ (fun y => ?_) els
  -- Σ_x [y = σ x] F y = F y
  have e2 : sumK Rg (fun x => Rg.mul (delta Rg y (σ x)) (F y)) els
      = sumK Rg (fun x => Rg.mul (delta Rg x (τ y)) (F y)) els :=
    sumK_ext Rg _ _ (fun x => by
      show Rg.mul (delta Rg y (σ x)) (F y) = Rg.mul (delta Rg x (τ y)) (F y)
      have : delta Rg (R := R) y (σ x) = delta Rg x (τ y) := by
        unfold delta
        by_cases h : y = σ x
        · have h' : x = τ y := by rw [h, hστ]
          rw [ite_pos' _ _ h, ite_pos' _ _ h']
        · have h' : ¬ x = τ y := fun h' => h (by rw [h', hτσ])
          rw [ite_neg' _ _ h, ite_neg' _ _ h']
      rw [this]) els
  rw [e2, ← sumK_mul, hc (τ y), Rg.one_mul]

/-- `f` extended by zero outside `H`. -/
def ext0 (inH : G → Bool) (f : G → R) (x : G) : R := if inH x = true then f x else Rg.zero

section Frob
variable (K : Grp G) (els : List G) (inH : G → Bool)

/-- Class function on `G`, ring-valued. -/
def ClassR (χ : G → R) : Prop := ∀ g y, χ (K.mul (K.mul g y) (K.inv g)) = χ y

/-- Induction: `(Ind f)(x) = Σ_g f°(g x g⁻¹)` (that is `|H|` times the usual normalisation). -/
def ind (f : G → R) (x : G) : R := sumK Rg (fun g => ext0 Rg inH f (K.mul (K.mul g x) (K.inv g))) els

/-- Ring-valued pairing `⟨a, b⟩ = Σ_x a(x) b(x⁻¹)`. -/
def pair (a b : G → R) : R := sumK Rg (fun x => Rg.mul (a x) (b (K.inv x))) els

omit [DecidableEq G] in
theorem conj_conj (g h x : G) :
    K.mul (K.mul g (K.mul (K.mul h x) (K.inv h))) (K.inv g)
      = K.mul (K.mul (K.mul g h) x) (K.inv (K.mul g h)) := by
  rw [inv_mul_rev, ← K.assoc, ← K.assoc, ← K.assoc, K.assoc g h x]

/-- **The induced function is a class function.** -/
theorem ind_class (hc : Complete Rg els) (f : G → R) (h x : G) :
    ind Rg K els inH f (K.mul (K.mul h x) (K.inv h)) = ind Rg K els inH f x := by
  show sumK Rg (fun g => ext0 Rg inH f (K.mul (K.mul g (K.mul (K.mul h x) (K.inv h))) (K.inv g))) els
    = sumK Rg (fun g => ext0 Rg inH f (K.mul (K.mul g x) (K.inv g))) els
  have e : sumK Rg (fun g => ext0 Rg inH f (K.mul (K.mul g (K.mul (K.mul h x) (K.inv h))) (K.inv g))) els
      = sumK Rg (fun g => (fun k => ext0 Rg inH f (K.mul (K.mul k x) (K.inv k))) (K.mul g h)) els :=
    sumK_ext Rg _ _ (fun g => by show ext0 Rg inH f _ = ext0 Rg inH f _; rw [conj_conj]) els
  rw [e]
  exact reindex Rg els hc (fun g => K.mul g h) (fun k => K.mul k (K.inv h))
    (fun g => by show K.mul (K.mul g h) (K.inv h) = g; rw [K.assoc, K.mul_inv, K.mul_one])
    (fun k => by show K.mul (K.mul k (K.inv h)) h = k; rw [K.assoc, K.inv_mul, K.mul_one])
    (fun k => ext0 Rg inH f (K.mul (K.mul k x) (K.inv k)))

omit [DecidableEq G] in
theorem conj_inv_conj (g x : G) :
    K.inv (K.mul (K.mul g x) (K.inv g)) = K.mul (K.mul g (K.inv x)) (K.inv g) := by
  rw [inv_mul_rev, inv_mul_rev, inv_inv, K.assoc]

/-- **Frobenius reciprocity** (transfer from `H` to `G` is adjoint to restriction):
    `⟨Ind f, χ⟩_G = |G| · Σ_{y ∈ H} f(y) χ(y⁻¹)` for every class function `χ` on `G`,
    with `|G| = Σ_g 1`. -/
theorem frobenius (hc : Complete Rg els) (f χ : G → R) (hχ : ClassR K χ) :
    pair Rg K els (ind Rg K els inH f) χ
      = Rg.mul (sumK Rg (fun _ => Rg.one) els)
          (sumK Rg (fun y => Rg.mul (ext0 Rg inH f y) (χ (K.inv y))) els) := by
  unfold pair ind
  have e1 : sumK Rg (fun x => Rg.mul (sumK Rg (fun g => ext0 Rg inH f (K.mul (K.mul g x) (K.inv g))) els) (χ (K.inv x))) els
      = sumK Rg (fun x => sumK Rg (fun g => Rg.mul (ext0 Rg inH f (K.mul (K.mul g x) (K.inv g))) (χ (K.inv x))) els) els :=
    sumK_ext Rg _ _ (fun x => sumK_mul Rg _ _ els) els
  rw [e1, sumK_swap]
  -- for each g: reindex x ↦ g x g⁻¹
  have e2 : ∀ g, sumK Rg (fun x => Rg.mul (ext0 Rg inH f (K.mul (K.mul g x) (K.inv g))) (χ (K.inv x))) els
      = sumK Rg (fun y => Rg.mul (ext0 Rg inH f y) (χ (K.inv y))) els := by
    intro g
    have e3 : sumK Rg (fun x => Rg.mul (ext0 Rg inH f (K.mul (K.mul g x) (K.inv g))) (χ (K.inv x))) els
        = sumK Rg (fun x => (fun y => Rg.mul (ext0 Rg inH f y) (χ (K.inv y))) (K.mul (K.mul g x) (K.inv g))) els :=
      sumK_ext Rg _ _ (fun x => by
        show Rg.mul (ext0 Rg inH f (K.mul (K.mul g x) (K.inv g))) (χ (K.inv x))
          = Rg.mul (ext0 Rg inH f (K.mul (K.mul g x) (K.inv g))) (χ (K.inv (K.mul (K.mul g x) (K.inv g))))
        rw [conj_inv_conj, hχ]) els
    rw [e3]
    exact reindex Rg els hc (fun x => K.mul (K.mul g x) (K.inv g)) (fun y => K.mul (K.mul (K.inv g) y) g)
      (fun x => by
        show K.mul (K.mul (K.inv g) (K.mul (K.mul g x) (K.inv g))) g = x
        rw [← K.assoc, ← K.assoc, K.inv_mul, K.one_mul, K.assoc, K.inv_mul, K.mul_one])
      (fun y => by
        show K.mul (K.mul g (K.mul (K.mul (K.inv g) y) g)) (K.inv g) = y
        rw [← K.assoc, ← K.assoc, K.mul_inv, K.one_mul, K.assoc, K.mul_inv, K.mul_one])
      (fun y => Rg.mul (ext0 Rg inH f y) (χ (K.inv y)))
  rw [sumK_ext Rg _ _ e2 els, sumK_mul Rg]
  exact sumK_ext Rg _ _ (fun _ => (Rg.one_mul _).symm) els

end Frob

end FiniteRecChain

#print axioms FiniteRecChain.ite_pos'
#print axioms FiniteRecChain.ite_neg'
#print axioms FiniteRecChain.delta_symm
#print axioms FiniteRecChain.delta_mul
#print axioms FiniteRecChain.delta_sum
#print axioms FiniteRecChain.pick
#print axioms FiniteRecChain.reindex
#print axioms FiniteRecChain.conj_conj
#print axioms FiniteRecChain.ind_class
#print axioms FiniteRecChain.conj_inv_conj
#print axioms FiniteRecChain.frobenius
