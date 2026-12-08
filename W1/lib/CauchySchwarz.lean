/-
  lib/CauchySchwarz.lean — T46 shared library, cycle 9: positive cone, Lagrange identity, Cauchy–Schwarz.

  The three trees have three order structures (YMChain.ORing / Positivity, NSChain.Cone, ns/DyadicSmallGlobal.OrdR), and
  Cauchy–Schwarz is done by hand at fixed size, as in cauchy_schwarz3 of ns/CFKernel. Here for general length:

    Pos K           positive cone: nn (x·x), nn closed under +, ·, nn 0     (same fields as YMChain.Positivity)
    sA, sB, sC      for a list of pairs l = [(a₁,b₁), …]: Σaᵢ², Σbᵢ², Σaᵢbᵢ
    lag             Σ_{i<j} (aᵢbⱼ − aⱼbᵢ)²  (recursively)
    lagrange        Σa² · Σb² − (Σab)² = lag l                          (any commutative ring)
    cauchy_schwarz  nn (Σa² · Σb² − (Σab)²)                             (given a positive cone)
    amgm2           nn (a² + b² − 2ab)

  Lean 4 core only, proofs by hand, no axioms. Ring computations via lib_ring.
-/
import W1.lib.RingTac

namespace LibCS
open DetChain LibRing

variable {R : Type} (K : CRing R)

structure Pos where
  nn : R → Prop
  nn_sq : ∀ x, nn (K.mul x x)
  nn_add : ∀ a b, nn a → nn b → nn (K.add a b)
  nn_mul : ∀ a b, nn a → nn b → nn (K.mul a b)
  nn_zero : nn K.zero

def sA : List (R × R) → R
  | [] => K.zero
  | p :: l => K.add (K.mul p.1 p.1) (sA l)

def sB : List (R × R) → R
  | [] => K.zero
  | p :: l => K.add (K.mul p.2 p.2) (sB l)

def sC : List (R × R) → R
  | [] => K.zero
  | p :: l => K.add (K.mul p.1 p.2) (sC l)

/-- Σ_{q ∈ l} (a q₂ − b q₁)². -/
def cross (a b : R) : List (R × R) → R
  | [] => K.zero
  | q :: l => K.add (K.mul (sub K (K.mul a q.2) (K.mul b q.1)) (sub K (K.mul a q.2) (K.mul b q.1))) (cross a b l)

/-- Σ_{i<j} (aᵢbⱼ − aⱼbᵢ)². -/
def lag : List (R × R) → R
  | [] => K.zero
  | p :: l => K.add (cross K p.1 p.2 l) (lag l)

theorem cross_eq (a b : R) : ∀ l : List (R × R),
    cross K a b l = sub K (K.add (K.mul (K.mul a a) (sB K l)) (K.mul (K.mul b b) (sA K l)))
      (K.mul (castZ K 2) (K.mul (K.mul a b) (sC K l)))
  | [] => by
    show K.zero = sub K (K.add (K.mul (K.mul a a) K.zero) (K.mul (K.mul b b) K.zero))
      (K.mul (castZ K 2) (K.mul (K.mul a b) K.zero))
    lib_ring
  | q :: l => by
    show K.add (K.mul (sub K (K.mul a q.2) (K.mul b q.1)) (sub K (K.mul a q.2) (K.mul b q.1))) (cross K a b l)
      = sub K (K.add (K.mul (K.mul a a) (K.add (K.mul q.2 q.2) (sB K l))) (K.mul (K.mul b b) (K.add (K.mul q.1 q.1) (sA K l))))
          (K.mul (castZ K 2) (K.mul (K.mul a b) (K.add (K.mul q.1 q.2) (sC K l))))
    rw [cross_eq a b l]; lib_ring

/-- **Lagrange identity.** -/
theorem lagrange : ∀ l : List (R × R),
    sub K (K.mul (sA K l) (sB K l)) (K.mul (sC K l) (sC K l)) = lag K l
  | [] => by show sub K (K.mul K.zero K.zero) (K.mul K.zero K.zero) = K.zero; lib_ring
  | p :: l => by
    show sub K (K.mul (K.add (K.mul p.1 p.1) (sA K l)) (K.add (K.mul p.2 p.2) (sB K l)))
        (K.mul (K.add (K.mul p.1 p.2) (sC K l)) (K.add (K.mul p.1 p.2) (sC K l)))
      = K.add (cross K p.1 p.2 l) (lag K l)
    rw [cross_eq, ← lagrange l]; lib_ring

theorem nn_cross (P : Pos K) (a b : R) : ∀ l, P.nn (cross K a b l)
  | [] => P.nn_zero
  | _ :: l => P.nn_add _ _ (P.nn_sq _) (nn_cross P a b l)

theorem nn_lag (P : Pos K) : ∀ l, P.nn (lag K l)
  | [] => P.nn_zero
  | p :: l => P.nn_add _ _ (nn_cross K P p.1 p.2 l) (nn_lag P l)

/-- **Cauchy–Schwarz.** (Σab)² ≤ Σa² Σb², i.e. the difference lies in the positive cone. -/
theorem cauchy_schwarz (P : Pos K) (l : List (R × R)) :
    P.nn (sub K (K.mul (sA K l) (sB K l)) (K.mul (sC K l) (sC K l))) := by
  rw [lagrange]; exact nn_lag K P l

/-- 2ab ≤ a² + b². -/
theorem amgm2 (P : Pos K) (a b : R) :
    P.nn (sub K (K.add (K.mul a a) (K.mul b b)) (K.mul (castZ K 2) (K.mul a b))) := by
  have e : sub K (K.add (K.mul a a) (K.mul b b)) (K.mul (castZ K 2) (K.mul a b)) = K.mul (sub K a b) (sub K a b) := by
    lib_ring
  rw [e]; exact P.nn_sq _

/-- Three elements (the cauchy_schwarz3 form of ns/CFKernel) as a corollary. -/
example (P : Pos K) (a1 a2 a3 b1 b2 b3 : R) :
    P.nn (sub K (K.mul (sA K [(a1, b1), (a2, b2), (a3, b3)]) (sB K [(a1, b1), (a2, b2), (a3, b3)]))
      (K.mul (sC K [(a1, b1), (a2, b2), (a3, b3)]) (sC K [(a1, b1), (a2, b2), (a3, b3)]))) :=
  cauchy_schwarz K P _

end LibCS

#print axioms LibCS.lagrange
#print axioms LibCS.cauchy_schwarz
#print axioms LibCS.amgm2
