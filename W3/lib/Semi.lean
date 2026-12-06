/-
  lib/Semi.lean — T46 shared library, cycle 4: a commutative-semiring normalizer and the natural-number tactic `lib_nat`.

  Most core Nat lemmas (Nat.mul_assoc, Nat.right_distrib, omega, simp arith …) bring in propext.
  So this builds a tool that closes Nat equations (a·(b+c)+… = …) without axioms.

    CSemi R           commutative semiring (+, ·, 0, 1, 8 laws + 0·a = 0)
    natS : CSemi Nat  from the hand-proved laws of FTAChain (no axioms)
    sound             equal normal forms (sorted lists of sorted monomials) give equal values in every commutative semiring
    lib_nat           reads the goal `lhs = rhs` (Nat +, ·, numerals, x^n (n a numeral), Nat.succ) and closes it with sound.
                      Other subexpressions (a - b, a / b, f x …) are atoms.

  Usage: `import lib.Semi`, then
      example (a b c : Nat) : (a + b) * (a + b) + 2 * c = a * a + 2 * (a * b + c) + b ^ 2 := by lib_nat

  Lean 4 core (the tactic uses `import Lean`), hand proofs, no axioms.
-/
import W3.FTAChain
import Lean

namespace LibSemi

structure CSemi (R : Type) where
  add : R → R → R
  mul : R → R → R
  zero : R
  one : R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  zero_mul : ∀ a, mul zero a = zero

section Defs
variable {R : Type} (K : CSemi R)

/-- a^n, the same shape as Nat.pow (a^(n+1) = a^n · a). -/
def pw (a : R) : Nat → R
  | 0 => K.one
  | n + 1 => K.mul (pw a n) a

/-- The image of a natural number n; in Nat definitionally n itself (n+1 = (n) + 1). -/
def cst : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (cst n) K.one

end Defs

inductive E where
  | var : Nat → E
  | const : Nat → E
  | add : E → E → E
  | mul : E → E → E
  | pow : E → Nat → E

def eval {R : Type} (K : CSemi R) (ρ : Nat → R) : E → R
  | .var i => ρ i
  | .const c => cst K c
  | .add a b => K.add (eval K ρ a) (eval K ρ b)
  | .mul a b => K.mul (eval K ρ a) (eval K ρ b)
  | .pow a n => pw K (eval K ρ a) n

/-! ## Normal form -/

abbrev P := List (List Nat)

def insN (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: l => cond (Nat.ble x y) (x :: y :: l) (y :: insN x l)

def sortN : List Nat → List Nat
  | [] => []
  | x :: l => insN x (sortN l)

def leL : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: l, y :: m => Nat.blt x y || (Nat.beq x y && leL l m)

def insM (x : List Nat) : P → P
  | [] => [x]
  | y :: l => cond (leL x y) (x :: y :: l) (y :: insM x l)

def sortP : P → P
  | [] => []
  | x :: l => insM x (sortP l)


/-! ### Merge sort (cycle 44) -/

def splitP : P → P × P
  | [] => ([], [])
  | [x] => ([x], [])
  | x :: y :: l => (x :: (splitP l).1, y :: (splitP l).2)

def mergeF : Nat → P → P → P
  | 0, a, b => a ++ b
  | f + 1, a, b =>
    match a with
    | [] => b
    | x :: xs =>
      match b with
      | [] => x :: xs
      | y :: ys => cond (leL x y) (x :: mergeF f xs (y :: ys)) (y :: mergeF f (x :: xs) ys)

def msortF : Nat → P → P
  | 0, p => p
  | f + 1, p =>
    match p with
    | [] => []
    | [x] => [x]
    | x :: y :: l => mergeF (l.length + 2) (msortF f (splitP (x :: y :: l)).1) (msortF f (splitP (x :: y :: l)).2)

def msort (p : P) : P := msortF p.length p

def mulMono (m : List Nat) (q : P) : P := q.map (fun n => sortN (m ++ n))

def mulP : P → P → P
  | [], _ => []
  | m :: p, q => mulMono m q ++ mulP p q

def rep : Nat → P
  | 0 => []
  | n + 1 => [] :: rep n

def powP (p : P) : Nat → P
  | 0 => [[]]
  | n + 1 => mulP (powP p n) p

def nf0 : E → P
  | .var i => [[i]]
  | .const c => rep c
  | .add a b => nf0 a ++ nf0 b
  | .mul a b => mulP (nf0 a) (nf0 b)
  | .pow a n => powP (nf0 a) n

def nf (e : E) : P := msort (nf0 e)

/-! ## Soundness -/

section Sound
variable {R : Type} (K : CSemi R)

theorem add_zero' (a : R) : K.add a K.zero = a := (K.add_comm _ _).trans (K.zero_add a)
theorem mul_one' (a : R) : K.mul a K.one = a := (K.mul_comm _ _).trans (K.one_mul a)
theorem mul_zero' (a : R) : K.mul a K.zero = K.zero := (K.mul_comm _ _).trans (K.zero_mul a)
theorem right_distrib' (a b c : R) : K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.distrib, K.mul_comm c a, K.mul_comm c b]
theorem add_left_comm' (a b c : R) : K.add a (K.add b c) = K.add b (K.add a c) := by
  rw [← K.add_assoc, K.add_comm a b, K.add_assoc]
theorem mul_left_comm' (a b c : R) : K.mul a (K.mul b c) = K.mul b (K.mul a c) := by
  rw [← K.mul_assoc, K.mul_comm a b, K.mul_assoc]

def evalM (ρ : Nat → R) : List Nat → R
  | [] => K.one
  | i :: m => K.mul (ρ i) (evalM ρ m)

def evalP (ρ : Nat → R) : P → R
  | [] => K.zero
  | m :: p => K.add (evalM K ρ m) (evalP ρ p)

theorem evalM_insN (ρ : Nat → R) (x : Nat) : ∀ m, evalM K ρ (insN x m) = K.mul (ρ x) (evalM K ρ m)
  | [] => rfl
  | y :: l => by
    show evalM K ρ (cond (Nat.ble x y) (x :: y :: l) (y :: insN x l)) = _
    cases Nat.ble x y with
    | true => rfl
    | false =>
      show K.mul (ρ y) (evalM K ρ (insN x l)) = K.mul (ρ x) (K.mul (ρ y) (evalM K ρ l))
      rw [evalM_insN ρ x l, mul_left_comm']

theorem evalM_sortN (ρ : Nat → R) : ∀ m, evalM K ρ (sortN m) = evalM K ρ m
  | [] => rfl
  | x :: l => by
    show evalM K ρ (insN x (sortN l)) = K.mul (ρ x) (evalM K ρ l)
    rw [evalM_insN, evalM_sortN ρ l]

theorem evalM_append (ρ : Nat → R) : ∀ m n, evalM K ρ (m ++ n) = K.mul (evalM K ρ m) (evalM K ρ n)
  | [], n => (K.one_mul _).symm
  | x :: m, n => by
    show K.mul (ρ x) (evalM K ρ (m ++ n)) = K.mul (K.mul (ρ x) (evalM K ρ m)) (evalM K ρ n)
    rw [evalM_append ρ m n, K.mul_assoc]

theorem evalP_append (ρ : Nat → R) : ∀ p q, evalP K ρ (p ++ q) = K.add (evalP K ρ p) (evalP K ρ q)
  | [], q => (K.zero_add _).symm
  | m :: p, q => by
    show K.add (evalM K ρ m) (evalP K ρ (p ++ q)) = K.add (K.add (evalM K ρ m) (evalP K ρ p)) (evalP K ρ q)
    rw [evalP_append ρ p q, K.add_assoc]

theorem evalP_insM (ρ : Nat → R) (x : List Nat) : ∀ p, evalP K ρ (insM x p) = K.add (evalM K ρ x) (evalP K ρ p)
  | [] => rfl
  | y :: l => by
    show evalP K ρ (cond (leL x y) (x :: y :: l) (y :: insM x l)) = _
    cases leL x y with
    | true => rfl
    | false =>
      show K.add (evalM K ρ y) (evalP K ρ (insM x l)) = K.add (evalM K ρ x) (K.add (evalM K ρ y) (evalP K ρ l))
      rw [evalP_insM ρ x l, add_left_comm']

theorem evalP_sortP (ρ : Nat → R) : ∀ p, evalP K ρ (sortP p) = evalP K ρ p
  | [] => rfl
  | x :: l => by
    show evalP K ρ (insM x (sortP l)) = K.add (evalM K ρ x) (evalP K ρ l)
    rw [evalP_insM, evalP_sortP ρ l]


theorem evalP_split (ρ : Nat → R) : ∀ p, K.add (evalP K ρ (splitP p).1) (evalP K ρ (splitP p).2) = evalP K ρ p
  | [] => K.zero_add _
  | [x] => add_zero' K _
  | x :: y :: l => by
    show K.add (K.add (evalM K ρ x) (evalP K ρ (splitP l).1)) (K.add (evalM K ρ y) (evalP K ρ (splitP l).2))
      = K.add (evalM K ρ x) (K.add (evalM K ρ y) (evalP K ρ l))
    rw [← evalP_split ρ l, K.add_assoc, add_left_comm' K (evalP K ρ (splitP l).1) (evalM K ρ y)]

theorem evalP_merge (ρ : Nat → R) : ∀ f a b, evalP K ρ (mergeF f a b) = K.add (evalP K ρ a) (evalP K ρ b)
  | 0, a, b => evalP_append K ρ a b
  | _ + 1, [], b => (K.zero_add _).symm
  | _ + 1, _ :: _, [] => (add_zero' K _).symm
  | f + 1, x :: xs, y :: ys => by
    show evalP K ρ (cond (leL x y) (x :: mergeF f xs (y :: ys)) (y :: mergeF f (x :: xs) ys))
      = K.add (K.add (evalM K ρ x) (evalP K ρ xs)) (K.add (evalM K ρ y) (evalP K ρ ys))
    cases leL x y with
    | true =>
      show K.add (evalM K ρ x) (evalP K ρ (mergeF f xs (y :: ys))) = _
      rw [evalP_merge ρ f xs (y :: ys), K.add_assoc]; rfl
    | false =>
      show K.add (evalM K ρ y) (evalP K ρ (mergeF f (x :: xs) ys)) = _
      rw [evalP_merge ρ f (x :: xs) ys]
      show K.add (evalM K ρ y) (K.add (K.add (evalM K ρ x) (evalP K ρ xs)) (evalP K ρ ys))
        = K.add (K.add (evalM K ρ x) (evalP K ρ xs)) (K.add (evalM K ρ y) (evalP K ρ ys))
      rw [add_left_comm']

theorem evalP_msortF (ρ : Nat → R) : ∀ f p, evalP K ρ (msortF f p) = evalP K ρ p
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | _ + 1, [_] => rfl
  | f + 1, x :: y :: l => by
    show evalP K ρ (mergeF (l.length + 2) (msortF f (splitP (x :: y :: l)).1) (msortF f (splitP (x :: y :: l)).2)) = _
    rw [evalP_merge, evalP_msortF ρ f, evalP_msortF ρ f, evalP_split]

theorem evalP_msort (ρ : Nat → R) (p : P) : evalP K ρ (msort p) = evalP K ρ p := evalP_msortF K ρ _ p

theorem evalP_mulMono (ρ : Nat → R) (m : List Nat) : ∀ q,
    evalP K ρ (mulMono m q) = K.mul (evalM K ρ m) (evalP K ρ q)
  | [] => (mul_zero' K _).symm
  | n :: q => by
    show K.add (evalM K ρ (sortN (m ++ n))) (evalP K ρ (mulMono m q))
      = K.mul (evalM K ρ m) (K.add (evalM K ρ n) (evalP K ρ q))
    rw [evalM_sortN, evalM_append, evalP_mulMono ρ m q, K.distrib]

theorem evalP_mulP (ρ : Nat → R) : ∀ p q, evalP K ρ (mulP p q) = K.mul (evalP K ρ p) (evalP K ρ q)
  | [], q => (K.zero_mul _).symm
  | m :: p, q => by
    show evalP K ρ (mulMono m q ++ mulP p q) = K.mul (K.add (evalM K ρ m) (evalP K ρ p)) (evalP K ρ q)
    rw [evalP_append, evalP_mulMono, evalP_mulP ρ p q, right_distrib']

theorem evalP_rep (ρ : Nat → R) : ∀ n, evalP K ρ (rep n) = cst K n
  | 0 => rfl
  | n + 1 => by
    show K.add K.one (evalP K ρ (rep n)) = K.add (cst K n) K.one
    rw [evalP_rep ρ n, K.add_comm]

theorem evalP_powP (ρ : Nat → R) (p : P) : ∀ n, evalP K ρ (powP p n) = pw K (evalP K ρ p) n
  | 0 => add_zero' K _
  | n + 1 => by
    show evalP K ρ (mulP (powP p n) p) = K.mul (pw K (evalP K ρ p) n) (evalP K ρ p)
    rw [evalP_mulP, evalP_powP ρ p n]

theorem eval_nf0 (ρ : Nat → R) : ∀ e, eval K ρ e = evalP K ρ (nf0 e)
  | .var i => by show ρ i = K.add (K.mul (ρ i) K.one) K.zero; rw [add_zero', mul_one']
  | .const c => (evalP_rep K ρ c).symm
  | .add a b => by
    show K.add (eval K ρ a) (eval K ρ b) = evalP K ρ (nf0 a ++ nf0 b)
    rw [evalP_append, eval_nf0 ρ a, eval_nf0 ρ b]
  | .mul a b => by
    show K.mul (eval K ρ a) (eval K ρ b) = evalP K ρ (mulP (nf0 a) (nf0 b))
    rw [evalP_mulP, eval_nf0 ρ a, eval_nf0 ρ b]
  | .pow a n => by
    show pw K (eval K ρ a) n = evalP K ρ (powP (nf0 a) n)
    rw [evalP_powP, eval_nf0 ρ a]

/-- **Soundness.** -/
theorem sound (ρ : Nat → R) (a b : E) (h : nf a = nf b) : eval K ρ a = eval K ρ b := by
  rw [eval_nf0, eval_nf0, ← evalP_msort K ρ (nf0 a), ← evalP_msort K ρ (nf0 b)]
  show evalP K ρ (nf a) = evalP K ρ (nf b)
  rw [h]

def asg (d : R) : List R → Nat → R
  | [], _ => d
  | a :: _, 0 => a
  | _ :: l, i + 1 => asg d l i

end Sound

/-! ## Natural numbers -/

/-- The commutative semiring structure of the natural numbers (hand-proved laws of FTAChain, no axioms). -/
def natS : CSemi Nat where
  add := Nat.add
  mul := Nat.mul
  zero := 0
  one := 1
  add_assoc := FTAChain.nadd_assoc
  add_comm := FTAChain.nadd_comm
  zero_add := FTAChain.nzero_add
  mul_assoc := fun a b c => FTAChain.nmul_assoc a b c
  mul_comm := FTAChain.nmul_comm
  one_mul := fun a => (FTAChain.nmul_comm 1 a).trans (FTAChain.nmul_one a)
  distrib := fun a b c => FTAChain.nleft_distrib a b c
  zero_mul := FTAChain.nzero_mul

namespace Tac
open Lean Meta Elab Tactic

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
  if let some k := e.rawNatLit? then return (.const k, mkApp (mkConst ``E.const) (mkNatLit k))
  match e.getAppFnArgs with
  | (``OfNat.ofNat, #[_, n, _]) =>
    match n.rawNatLit? with
    | some k => return (.const k, mkApp (mkConst ``E.const) (mkNatLit k))
    | none => atom
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) | (``Nat.add, #[a, b]) => bin .add ``E.add a b
  | (``HMul.hMul, #[_, _, _, _, a, b]) | (``Nat.mul, #[a, b]) => bin .mul ``E.mul a b
  | (``Nat.succ, #[a]) => do
    let (x, ex) ← reify a
    return (.add x (.const 1), mkApp2 (mkConst ``E.add) ex (mkApp (mkConst ``E.const) (mkNatLit 1)))
  | (``HPow.hPow, #[_, _, _, _, a, n]) | (``Nat.pow, #[a, n]) => do
    match ← liftM (m := MetaM) (evalNat n).run with
    | some k =>
      let (x, ex) ← reify a
      return (.pow x k, mkApp2 (mkConst ``E.pow) ex (mkNatLit k))
    | none => atom
  | _ => atom

/-- `lib_nat`: closes natural-number equations (+, ·, numerals, ^numeral) by comparing normal forms. -/
elab "lib_nat" : tactic => withMainContext do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData
  let some (ty, lhs, rhs) := t.eq? | throwError "lib_nat: the goal is not an equation"
  unless ← isDefEq ty (mkConst ``Nat) do throwError "lib_nat: not a Nat equation"
  let ((a, ea), as1) ← (reify lhs).run #[]
  let ((b, eb), as2) ← (reify rhs).run as1
  unless decide (nf a = nf b) do throwError "lib_nat: the normal forms differ"
  let natT := mkConst ``Nat
  let K := mkConst ``natS
  let lst ← mkListLit natT as2.toList
  let ρ := mkApp3 (mkConst ``asg) natT (mkNatLit 0) lst
  let nfa := mkApp (mkConst ``nf) ea
  let nfb := mkApp (mkConst ``nf) eb
  let h ← mkExpectedTypeHint (← mkEqRefl nfa) (← mkEq nfa nfb)
  let pf := mkAppN (mkConst ``sound) #[natT, K, ρ, ea, eb, h]
  g.assign (← mkExpectedTypeHint pf t)
  replaceMainGoal []

end Tac

/-! ## Tests -/

theorem ex1 (a b c : Nat) : (a + b) * (a + b) + 2 * c = a * a + 2 * (a * b + c) + b ^ 2 := by lib_nat

theorem ex2 (a b c d : Nat) : (a * c + b * d) * (a * c + b * d) + (a * d + b * c) * (a * d + b * c)
    = (a * a + b * b) * (c * c + d * d) + 4 * (a * b * c * d) := by lib_nat

theorem ex3 (n : Nat) : Nat.succ n * Nat.succ n = n * n + 2 * n + 1 := by lib_nat

/-- Subtraction and function values are atoms. -/
theorem ex4 (f : Nat → Nat) (a b : Nat) : (f a - b) * 2 + f (a + b) = f (a + b) + (f a - b) + (f a - b) := by lib_nat

/-- False equations are rejected. -/
example (a b : Nat) : True := by
  have : a * b = a + b ∨ True := by
    fail_if_success (apply Or.inl; lib_nat)
    exact Or.inr trivial
  trivial

end LibSemi

#print axioms LibSemi.sound
#print axioms LibSemi.ex1
#print axioms LibSemi.ex2
#print axioms LibSemi.ex3
#print axioms LibSemi.ex4
