/-
  lib/GroupSum.lean — T46 shared library, cycle 24: sums over finite groups, double counting, orbit–stabilizer.

  LANGLANDS_LOG: "group action — needs orbits as finite sets; Burnside's lemma". The groundwork for that.
    Grp G                      group (mul, inv, one; associativity, identity, left/right inverses)
    Act G X                    action (act one x = x, act (g h) x = act g (act h x))
    ind b                      natural-number indicator of a Bool (1 / 0)
    OneHot l z                 Σ_{h∈l} [h = z] = 1    (z occurs exactly once in l)
    pick                       OneHot l z ⇒ Σ_{g∈l} [g = z]·f g = f z
    reindex                    els lists G once each ⇒ Σ_h f (g₀ h) = Σ_g f g
    double_count               Σ_g |Fix g| = Σ_x |Stab x|
    orbit_stabilizer           O lists the orbit of x once each ⇒ |G| = |O| · |Stab x|
  Counting uses the natural-number sum LibSum.sum LibSemi.natS.

  Lean 4 core only, proofs by hand, no axioms.
-/
import W1.lib.Sum

namespace LibGS
open LibSum LibSemi

structure Grp (G : Type) where
  mul : G → G → G
  inv : G → G
  one : G
  assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one

structure Act {G : Type} (K : Grp G) (X : Type) where
  act : G → X → X
  act_one : ∀ x, act K.one x = x
  act_mul : ∀ g h x, act (K.mul g h) x = act g (act h x)

def ind (b : Bool) : Nat := cond b 1 0

/-- Shorthand for a Nat sum. -/
abbrev S {A : Type} (f : A → Nat) (l : List A) : Nat := sum natS f l

def OneHot {A : Type} [DecidableEq A] (l : List A) (z : A) : Prop := S (fun h => ind (decide (h = z))) l = 1

theorem S_mul_const {A : Type} (f : A → Nat) (c : Nat) : ∀ l : List A, S (fun a => f a * c) l = S f l * c
  | [] => by show 0 = 0 * c; lib_nat
  | a :: l => by
    show f a * c + S (fun a => f a * c) l = (f a + S f l) * c
    rw [S_mul_const f c l]; lib_nat

theorem S_ext {A : Type} {f g : A → Nat} (h : ∀ a, f a = g a) (l : List A) : S f l = S g l :=
  sum_ext natS f g h l

theorem S_swap {A B : Type} (g : A → B → Nat) (bs : List B) (as : List A) :
    S (fun a => S (fun b => g a b) bs) as = S (fun b => S (fun a => g a b) as) bs := sum_swap natS g bs as

/-- [g = z] f g = [g = z] f z. -/
theorem ind_mul {A : Type} [DecidableEq A] (f : A → Nat) (z g : A) :
    ind (decide (g = z)) * f g = ind (decide (g = z)) * f z := by
  cases h : decide (g = z) with
  | false => show 0 * f g = 0 * f z; lib_nat
  | true => rw [of_decide_eq_true h]

/-- **Selection.** -/
theorem pick {A : Type} [DecidableEq A] (l : List A) (z : A) (hz : OneHot l z) (f : A → Nat) :
    S (fun g => ind (decide (g = z)) * f g) l = f z := by
  rw [S_ext (ind_mul f z), S_mul_const (fun g => ind (decide (g = z))) (f z) l]
  unfold OneHot at hz
  rw [hz]; lib_nat

/-- If two propositions have the same truth value, their decide values agree (axiom-free: implications both ways). -/
theorem decide_congr {p q : Prop} [Decidable p] [Decidable q] (h1 : p → q) (h2 : q → p) : decide p = decide q := by
  cases hp : decide p with
  | true => exact (decide_eq_true (h1 (of_decide_eq_true hp))).symm
  | false =>
    cases hq : decide q with
    | false => rfl
    | true => exact absurd (h2 (of_decide_eq_true hq)) (fun hp' => by rw [decide_eq_true hp'] at hp; exact Bool.noConfusion hp)

section Group
variable {G : Type} [DecidableEq G] (K : Grp G) (els : List G) (hG : ∀ z, OneHot els z)
include hG

/-- **Reindexing.** Σ_h f (g₀ h) = Σ_g f g. -/
theorem reindex (g0 : G) (f : G → Nat) : S (fun h => f (K.mul g0 h)) els = S f els := by
  have e1 : S (fun h => f (K.mul g0 h)) els = S (fun h => S (fun g => ind (decide (g = K.mul g0 h)) * f g) els) els :=
    S_ext (fun h => (pick els (K.mul g0 h) (hG _) f).symm) els
  rw [e1, S_swap]
  have e2 : ∀ g, S (fun h => ind (decide (g = K.mul g0 h)) * f g) els = f g := by
    intro g
    have : ∀ h, ind (decide (g = K.mul g0 h)) * f g = ind (decide (h = K.mul (K.inv g0) g)) * 1 * f g := by
      intro h
      have dc : decide (g = K.mul g0 h) = decide (h = K.mul (K.inv g0) g) := decide_congr
        (fun e => by rw [e, ← K.assoc, K.inv_mul, K.one_mul])
        (fun e => by rw [e, ← K.assoc, K.mul_inv, K.one_mul])
      rw [dc]; lib_nat
    rw [S_ext this, S_mul_const (fun h => ind (decide (h = K.mul (K.inv g0) g)) * 1) (f g) els,
      S_ext (fun h => (show ind (decide (h = K.mul (K.inv g0) g)) * 1 = ind (decide (h = K.mul (K.inv g0) g)) by lib_nat))]
    have := hG (K.mul (K.inv g0) g)
    unfold OneHot at this
    rw [this]; lib_nat
  exact S_ext e2 els

end Group

section Action
variable {G X : Type} [DecidableEq G] [DecidableEq X] (K : Grp G) (A : Act K X)

/-- Number of fixed points and size of the stabilizer. -/
def fixN (xs : List X) (g : G) : Nat := S (fun x => ind (decide (A.act g x = x))) xs
def stabN (els : List G) (x : X) : Nat := S (fun g => ind (decide (A.act g x = x))) els

omit [DecidableEq G] in
/-- **Double counting.** Σ_g |Fix g| = Σ_x |Stab x|. -/
theorem double_count (els : List G) (xs : List X) :
    S (fixN K A xs) els = S (stabN K A els) xs :=
  S_swap (fun g x => ind (decide (A.act g x = x))) xs els

theorem S_const {A : Type} (c : Nat) : ∀ l : List A, S (fun _ => c) l = l.length * c
  | [] => by show 0 = 0 * c; lib_nat
  | _ :: l => by
    show c + S (fun _ => c) l = (l.length + 1) * c
    rw [S_const c l]; lib_nat

/-- **Orbit–stabilizer.** If O lists the orbit of x once each, then |G| = |O| · |Stab x|. -/
theorem orbit_stabilizer (els : List G) (hG : ∀ z, OneHot els z) (x : X) (O : List X)
    (hO1 : ∀ g, S (fun y => ind (decide (A.act g x = y))) O = 1)
    (hO2 : ∀ y, y ∈ O → ∃ g0, y = A.act g0 x) :
    els.length = O.length * stabN K A els x := by
  have e1 : els.length = S (fun g => S (fun y => ind (decide (A.act g x = y))) O) els := by
    rw [S_ext hO1, S_const 1]; lib_nat
  rw [e1, S_swap]
  have e2 : ∀ y, y ∈ O → S (fun g => ind (decide (A.act g x = y))) els = stabN K A els x := by
    intro y hy
    obtain ⟨g0, rfl⟩ := hO2 y hy
    rw [← reindex K els hG g0 (fun g => ind (decide (A.act g x = A.act g0 x)))]
    apply S_ext
    intro h
    show ind (decide (A.act (K.mul g0 h) x = A.act g0 x)) = ind (decide (A.act h x = x))
    have dc : decide (A.act (K.mul g0 h) x = A.act g0 x) = decide (A.act h x = x) := decide_congr
      (fun e => by
        calc A.act h x = A.act (K.mul (K.mul (K.inv g0) g0) h) x := by rw [K.inv_mul, K.one_mul]
          _ = A.act (K.inv g0) (A.act (K.mul g0 h) x) := by rw [K.assoc, A.act_mul]
          _ = A.act (K.inv g0) (A.act g0 x) := by rw [e]
          _ = x := by rw [← A.act_mul, K.inv_mul, A.act_one])
      (fun e => by rw [A.act_mul, e])
    rw [dc]
  rw [show S (fun y => S (fun g => ind (decide (A.act g x = y))) els) O = S (fun _ => stabN K A els x) O
      from sum_ext_mem natS _ _ O e2, S_const]

end Action

end LibGS

#print axioms LibGS.pick
#print axioms LibGS.reindex
#print axioms LibGS.double_count
#print axioms LibGS.orbit_stabilizer
