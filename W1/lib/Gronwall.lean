/-
  lib/Gronwall.lean — T46 shared library, cycle 14: order tools and the discrete Grönwall inequality.

  With a positive cone P : LibCS.Pos K, set the order le x y := nn (y − x).
    le_refl, le_trans, le_add, le_mul_left (0 ≤ c), le_of_nn …   order basics
    comparison     u(n+1) ≤ cₙ u(n) + bₙ, cₙ ≥ 0, v(n+1) = cₙ v(n) + bₙ, u 0 ≤ v 0  ⇒  u n ≤ v n   (comparison principle)
    gronwall       u(n+1) ≤ c·u(n) + b, c ≥ 0  ⇒  u n ≤ cⁿ u₀ + b·(1 + c + … + c^(n−1))
    gronwall_hom   b = 0: u n ≤ cⁿ u₀
  (Discrete version used for energy estimates / iterative estimates in ns, ym.) Ring computations via lib_ring.

  Lean 4 core only, proofs by hand, no axioms.
-/
import W1.lib.CauchySchwarz

namespace LibGron
open DetChain LibRing LibCS

variable {R : Type} (K : CRing R) (P : Pos K)

def le (x y : R) : Prop := P.nn (sub K y x)

theorem le_refl (x : R) : le K P x x := by
  unfold le; rw [show sub K x x = K.zero by lib_ring]; exact P.nn_zero

theorem le_trans {x y z : R} (h1 : le K P x y) (h2 : le K P y z) : le K P x z := by
  unfold le at *
  rw [show sub K z x = K.add (sub K z y) (sub K y x) by lib_ring]
  exact P.nn_add _ _ h2 h1

theorem le_add {x y : R} (b : R) (h : le K P x y) : le K P (K.add x b) (K.add y b) := by
  unfold le at *
  rw [show sub K (K.add y b) (K.add x b) = sub K y x by lib_ring]; exact h

theorem le_add2 {x y x' y' : R} (h : le K P x y) (h' : le K P x' y') : le K P (K.add x x') (K.add y y') := by
  unfold le at *
  rw [show sub K (K.add y y') (K.add x x') = K.add (sub K y x) (sub K y' x') by lib_ring]
  exact P.nn_add _ _ h h'

theorem le_mul_left {x y c : R} (hc : P.nn c) (h : le K P x y) : le K P (K.mul c x) (K.mul c y) := by
  unfold le at *
  rw [show sub K (K.mul c y) (K.mul c x) = K.mul c (sub K y x) by lib_ring]
  exact P.nn_mul _ _ hc h

theorem nn_of_le_zero {x : R} (h : le K P K.zero x) : P.nn x := by
  unfold le at h; rw [show sub K x K.zero = x by lib_ring] at h; exact h

/-- **Comparison principle.** -/
theorem comparison (u v c b : Nat → R) (hc : ∀ n, P.nn (c n))
    (hu : ∀ n, le K P (u (n + 1)) (K.add (K.mul (c n) (u n)) (b n)))
    (hv : ∀ n, v (n + 1) = K.add (K.mul (c n) (v n)) (b n))
    (h0 : le K P (u 0) (v 0)) : ∀ n, le K P (u n) (v n)
  | 0 => h0
  | n + 1 => by
    rw [hv n]
    exact le_trans K P (hu n) (le_add K P (b n) (le_mul_left K P (hc n) (comparison u v c b hc hu hv h0 n)))

/-- 1 + c + … + c^(n−1). -/
def gs (c : R) : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (K.mul c (gs c n)) K.one

/-- Closed-form solution. -/
def sol (c b u0 : R) (n : Nat) : R := K.add (K.mul (pw K c n) u0) (K.mul b (gs K c n))

theorem sol_succ (c b u0 : R) (n : Nat) : sol K c b u0 (n + 1) = K.add (K.mul c (sol K c b u0 n)) b := by
  show K.add (K.mul (K.mul (pw K c n) c) u0) (K.mul b (K.add (K.mul c (gs K c n)) K.one))
    = K.add (K.mul c (K.add (K.mul (pw K c n) u0) (K.mul b (gs K c n)))) b
  lib_ring

/-- **Discrete Grönwall.** u(n+1) ≤ c u(n) + b, c ≥ 0 ⇒ u n ≤ cⁿ u₀ + b (1 + c + … + c^(n−1)). -/
theorem gronwall (u : Nat → R) (c b : R) (hc : P.nn c)
    (hu : ∀ n, le K P (u (n + 1)) (K.add (K.mul c (u n)) b)) (n : Nat) :
    le K P (u n) (K.add (K.mul (pw K c n) (u 0)) (K.mul b (gs K c n))) :=
  comparison K P u (sol K c b (u 0)) (fun _ => c) (fun _ => b) (fun _ => hc) hu
    (fun n => sol_succ K c b (u 0) n)
    (by show le K P (u 0) (K.add (K.mul K.one (u 0)) (K.mul b K.zero))
        rw [show K.add (K.mul K.one (u 0)) (K.mul b K.zero) = u 0 by lib_ring]; exact le_refl K P _) n

/-- Homogeneous: u(n+1) ≤ c u(n) ⇒ u n ≤ cⁿ u₀. -/
theorem gronwall_hom (u : Nat → R) (c : R) (hc : P.nn c)
    (hu : ∀ n, le K P (u (n + 1)) (K.mul c (u n))) (n : Nat) : le K P (u n) (K.mul (pw K c n) (u 0)) := by
  have h := gronwall K P u c K.zero hc (fun n => by
    rw [show K.add (K.mul c (u n)) K.zero = K.mul c (u n) by lib_ring]; exact hu n) n
  rw [show K.add (K.mul (pw K c n) (u 0)) (K.mul K.zero (gs K c n)) = K.mul (pw K c n) (u 0) by lib_ring] at h
  exact h

end LibGron

#print axioms LibGron.le_trans
#print axioms LibGron.comparison
#print axioms LibGron.gronwall
#print axioms LibGron.gronwall_hom
