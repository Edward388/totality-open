/-
  lib/RingTac.lean — T46 shared library, cycle 2: the `lib_ring` tactic (calls the lib/Ring normalizer automatically).

  It reads (reifies) both sides of the goal `lhs = rhs` into LibRing.E, checks in advance that the normal forms agree, and
  builds the proof term  LibRing.sound K (LibRing.asg K [atoms]) eₗ eᵣ (Eq.refl _)  directly.
  Recognized operations (K : DetChain.CRing R):
      K.add, K.mul, K.neg, K.zero, K.one, LibRing.sub K, LibRing.pw K a n (n a numeral),
      LibRing.castZ K c (c an integer numeral), LibRing.castN K n (n a numeral).
  Every other subexpression is an atom (a variable; structurally equal atoms are the same variable).
  The kernel re-checks the proof (`sound` + the computation of `nf`), so the tactic adds no axioms.

  Usage:  `import lib.RingTac`  and then
      example (K : CRing R) (x y : R) : K.mul (LibRing.sub K x y) (K.add x y) = LibRing.sub K (K.mul x x) (K.mul y y) := by
        lib_ring
  Expressions wrapped in definitions (det2 etc.) are unfolded first with `unfold` or `show`.

  Lean 4 core (metaprogramming via `import Lean`), no axioms.
-/
import W1.lib.Ring
import Lean

namespace LibRing.Tac
open Lean Meta Elab Tactic

/-- Reading integer numerals: `OfNat.ofNat n`, `Int.ofNat n`, `-x`, `Int.negSucc n`. -/
partial def readInt? (e : Expr) : MetaM (Option Int) := do
  let e ← instantiateMVars e
  if let some n ← getIntValue? e then return some n
  if let some n ← getNatValue? e then return some (Int.ofNat n)
  match e.getAppFnArgs with
  | (``Neg.neg, #[_, _, x]) => return (← readInt? x).map (fun n => -n)
  | (``Int.ofNat, #[x]) => return (← (evalNat x).run).map Int.ofNat
  | (``Int.negSucc, #[x]) => return (← (evalNat x).run).map Int.negSucc
  | (``OfNat.ofNat, #[_, x, _]) => return (← (evalNat x).run).map Int.ofNat
  | _ => return none

partial def reify (e : Expr) : StateT (Array Expr) MetaM (E × Expr) := do
  let e ← instantiateMVars e
  let atom : StateT (Array Expr) MetaM (E × Expr) := do
    let as ← get
    let i ← match as.findIdx? (· == e) with
      | some i => pure i
      | none => do set (as.push e); pure as.size
    return (.var i, mkApp (mkConst ``E.var) (mkNatLit i))
  let bin (f : E → E → E) (n : Name) (a b : Expr) : StateT (Array Expr) MetaM (E × Expr) := do
    let (x, ex) ← reify a
    let (y, ey) ← reify b
    return (f x y, mkApp2 (mkConst n) ex ey)
  match e.getAppFnArgs with
  | (``DetChain.CRing.add, #[_, _, a, b]) => bin .add ``E.add a b
  | (``DetChain.CRing.mul, #[_, _, a, b]) => bin .mul ``E.mul a b
  | (``LibRing.sub, #[_, _, a, b]) => bin .sub ``E.sub a b
  | (``DetChain.CRing.neg, #[_, _, a]) => do
    let (x, ex) ← reify a
    return (.neg x, mkApp (mkConst ``E.neg) ex)
  | (``DetChain.CRing.zero, #[_, _]) => return (.zero, mkConst ``E.zero)
  | (``DetChain.CRing.one, #[_, _]) => return (.one, mkConst ``E.one)
  | (``LibRing.pw, #[_, _, a, n]) => do
    match ← liftM (m := MetaM) (evalNat n).run with
    | some k =>
      let (x, ex) ← reify a
      return (.pow x k, mkApp2 (mkConst ``E.pow) ex (mkNatLit k))
    | none => atom
  | (``LibRing.castZ, #[_, _, c]) => do
    match ← readInt? c with
    | some k => return (.const k, mkApp (mkConst ``E.const) (toExpr k))
    | none => atom
  | (``LibRing.castN, #[_, _, c]) => do
    match ← liftM (m := MetaM) (evalNat c).run with
    | some k => return (.const (Int.ofNat k), mkApp (mkConst ``E.const) (toExpr (Int.ofNat k)))
    | none => atom
  | _ => atom

/-- The (R, K) of the first CRing operation met in the expression. -/
partial def findK (e : Expr) : Option (Expr × Expr) :=
  match e.getAppFnArgs with
  | (``DetChain.CRing.add, #[r, k, _, _]) | (``DetChain.CRing.mul, #[r, k, _, _])
  | (``DetChain.CRing.neg, #[r, k, _]) | (``DetChain.CRing.zero, #[r, k])
  | (``DetChain.CRing.one, #[r, k]) | (``LibRing.sub, #[r, k, _, _])
  | (``LibRing.pw, #[r, k, _, _]) | (``LibRing.castZ, #[r, k, _])
  | (``LibRing.castN, #[r, k, _]) => some (r, k)
  | _ => none

/-- `lib_ring`: closes commutative-ring (DetChain.CRing) identities by comparing normal forms. -/
elab "lib_ring" : tactic => withMainContext do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData
  let some (_, lhs, rhs) := t.eq? | throwError "lib_ring: the goal is not an equation"
  let some (R, K) := (findK lhs).orElse (fun _ => findK rhs)
    | throwError "lib_ring: no CRing operation found"
  let ((a, ea), as1) ← (reify lhs).run #[]
  let ((b, eb), as2) ← (reify rhs).run as1
  unless decide (nf a = nf b) do
    throwError "lib_ring: normal forms differ (not equal as integer polynomials)"
  let _ := as1
  let lst ← mkListLit R as2.toList
  let ρ := mkApp3 (mkConst ``LibRing.asg) R K lst
  let nfa := mkApp (mkConst ``LibRing.nf) ea
  let nfb := mkApp (mkConst ``LibRing.nf) eb
  let h ← mkExpectedTypeHint (← mkEqRefl nfa) (← mkEq nfa nfb)
  let pf := mkAppN (mkConst ``LibRing.sound) #[R, K, ρ, ea, eb, h]
  g.assign (← mkExpectedTypeHint pf t)
  replaceMainGoal []

end LibRing.Tac

/-! ## Tests -/
section Tests
open DetChain LibRing
variable {R : Type} (K : CRing R)

theorem LibRing.tac_ex1 (x y : R) :
    K.mul (sub K x y) (K.add x y) = sub K (K.mul x x) (K.mul y y) := by lib_ring

theorem LibRing.tac_ex2 (a b c d : R) :
    K.mul (K.add (pw K a 2) (pw K b 2)) (K.add (pw K c 2) (pw K d 2))
      = K.add (pw K (sub K (K.mul a c) (K.mul b d)) 2) (pw K (K.add (K.mul a d) (K.mul b c)) 2) := by lib_ring

theorem LibRing.tac_ex3 (x : R) :
    K.add (sub K (K.mul (castZ K 2) x) (K.mul (castZ K 5) x)) (K.mul (castZ K 3) x) = K.zero := by lib_ring

/-- Multiplicativity of the 2×2 determinant. -/
theorem LibRing.tac_ex4 (a b c d e g h i : R) :
    K.mul (sub K (K.mul a d) (K.mul b c)) (sub K (K.mul e i) (K.mul g h))
      = sub K (K.mul (K.add (K.mul a e) (K.mul b h)) (K.add (K.mul c g) (K.mul d i)))
              (K.mul (K.add (K.mul a g) (K.mul b i)) (K.add (K.mul c e) (K.mul d h))) := by lib_ring

theorem LibRing.tac_ex5 (f : Nat → R) :
    K.neg (K.neg (K.add (f 0) (K.mul (f 1) K.one))) = K.add (f 1) (K.add (f 0) K.zero) := by lib_ring

/-- Atoms: function values f 0, f 1 are variables too. -/
example (f : Nat → R) : K.add (f 0) (f 1) = K.add (f 1) (f 0) := by lib_ring

/-- False identities are rejected. -/
example (x y : R) : True := by
  have : K.mul x y = K.add x y ∨ True := by
    fail_if_success (apply Or.inl; lib_ring)
    exact Or.inr trivial
  trivial

end Tests

#print axioms LibRing.tac_ex1
#print axioms LibRing.tac_ex2
#print axioms LibRing.tac_ex3
#print axioms LibRing.tac_ex4
#print axioms LibRing.tac_ex5
