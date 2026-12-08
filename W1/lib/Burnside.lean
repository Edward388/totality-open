/-
  lib/Burnside.lean — T46 shared library, cycle 25: Burnside's lemma.

  The orbits are given as a list orbs = [O₁, …, O_t], and X is enumerated as their concatenation join orbs. Each Oᵢ is IsOrbit:
    nonempty, for each element "g x lies in Oᵢ exactly once" (Σ_{y∈O}[g x = y] = 1), and transitivity (∀ x y ∈ O, ∃ g, y = g x).
    nat_cancel           a·n = b·n, n > 0 ⇒ a = b
    sum_stab_orbit       Σ_{x∈O} |Stab x| = |G|
    burnside             Σ_{g∈G} |Fix g| = t · |G|        (number of orbits × group order)
  Built on lib/GroupSum (double counting, orbit–stabilizer).

  Lean 4 core only, proofs by hand, no axioms.
-/
import W1.lib.GroupSum
import W1.lib.IntRing

namespace LibBurnside
open LibSum LibSemi LibGS

theorem nat_cancel {n : Nat} (hn : 0 < n) : ∀ a b : Nat, a * n = b * n → a = b
  | 0, 0, _ => rfl
  | 0, b + 1, h => by
    cases n with
    | zero => exact absurd hn (Nat.lt_irrefl 0)
    | succ n' =>
      rw [show 0 * (n' + 1) = 0 by lib_nat, show (b + 1) * (n' + 1) = (b * (n' + 1) + n') + 1 by lib_nat] at h
      exact Nat.noConfusion h
  | a + 1, 0, h => by
    cases n with
    | zero => exact absurd hn (Nat.lt_irrefl 0)
    | succ n' =>
      rw [show 0 * (n' + 1) = 0 by lib_nat, show (a + 1) * (n' + 1) = (a * (n' + 1) + n') + 1 by lib_nat] at h
      exact Nat.noConfusion h
  | a + 1, b + 1, h => by
    rw [show (a + 1) * n = a * n + n by lib_nat, show (b + 1) * n = b * n + n by lib_nat] at h
    exact congrArg (· + 1) (nat_cancel hn a b (LibInt.nadd_right_cancel n h))

def join {A : Type} : List (List A) → List A
  | [] => []
  | l :: ls => l ++ join ls

section
variable {G X : Type} [DecidableEq G] [DecidableEq X] (K : Grp G) (A : Act K X)

def IsOrbit (O : List X) : Prop :=
  O ≠ [] ∧ (∀ x, x ∈ O → ∀ g, S (fun y => ind (decide (A.act g x = y))) O = 1) ∧
    (∀ x y, x ∈ O → y ∈ O → ∃ g, y = A.act g x)

theorem S_join {B : Type} (f : B → Nat) : ∀ ls : List (List B), S f (join ls) = S (fun l => S f l) ls
  | [] => rfl
  | l :: ls => by
    show S f (l ++ join ls) = S f l + S (fun l => S f l) ls
    rw [show S f (l ++ join ls) = S f l + S f (join ls) from sum_append natS f l (join ls), S_join f ls]

theorem len_pos {B : Type} : ∀ {l : List B}, l ≠ [] → 0 < l.length
  | [], h => absurd rfl h
  | _ :: _, _ => Nat.succ_le_succ (Nat.zero_le _)

/-- The sum of stabilizer sizes over one orbit is |G|. -/
theorem sum_stab_orbit (els : List G) (hG : ∀ z, OneHot els z) (O : List X) (hO : IsOrbit K A O) :
    S (stabN K A els) O = els.length := by
  have hpos := len_pos hO.1
  apply nat_cancel hpos
  -- Σ_{x∈O} |Stab x| · |O| = Σ_{x∈O} |G| = |O| · |G|
  rw [← S_mul_const (stabN K A els) O.length O]
  have e : ∀ x, x ∈ O → stabN K A els x * O.length = els.length := by
    intro x hx
    rw [orbit_stabilizer K A els hG x O (hO.2.1 x hx) (fun y hy => hO.2.2 x y hx hy)]
    lib_nat
  rw [show S (fun x => stabN K A els x * O.length) O = S (fun _ => els.length) O from sum_ext_mem natS _ _ O e,
    S_const]
  lib_nat

/-- **Burnside.** Σ_g |Fix g| = (number of orbits) · |G|. -/
theorem burnside (els : List G) (hG : ∀ z, OneHot els z) (orbs : List (List X))
    (h : ∀ O, O ∈ orbs → IsOrbit K A O) :
    S (fixN K A (join orbs)) els = orbs.length * els.length := by
  rw [double_count, S_join]
  rw [show S (fun l => S (stabN K A els) l) orbs = S (fun _ => els.length) orbs
      from sum_ext_mem natS _ _ orbs (fun O hO => sum_stab_orbit K A els hG O (h O hO)), S_const]

end

end LibBurnside

#print axioms LibBurnside.nat_cancel
#print axioms LibBurnside.sum_stab_orbit
#print axioms LibBurnside.burnside
