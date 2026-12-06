/-
  lib/Ring.lean — T46 shared library, cycle 1: a commutative-ring normalizer with subtraction, negation, integer constants and powers.

  Extended from totality2/work/tools/RingNorm.lean (semiring, + and · only). Depends on DetChain (CRing) only.

  Expressions `E`: variables, 0, 1, integer constants, +, ·, negation, subtraction, natural-number powers.
  Normal form: a list of terms (sign, monomial). A monomial is a sorted list of variable indices (repetition = exponent),
  a coefficient k is |k| copies of the same term. After sorting, + and − of the same monomial cancel on a stack.
      sound : nf a = nf b → eval K ρ a = eval K ρ b          (every commutative ring K)
  Two expressions equal as integer polynomials have the same normal form (sorting + cancellation gives a unique result). Checked by `by decide` or `rfl`.

  Usage (copy to work/lib/Ring.lean of the working tree, "lib.Ring" in the lakefile roots, `import lib.Ring`):
    theorem t (x y : R) : K.mul (sub K x y) (K.add x y) = sub K (pw K x 2) (pw K y 2) :=
      LibRing.sound K (LibRing.asg K [x, y])
        (.mul (.sub (.var 0) (.var 1)) (.add (.var 0) (.var 1))) (.sub (.pow (.var 0) 2) (.pow (.var 1) 2)) rfl
  (When both sides are written as E, `eval` unfolds definitionally to the original expression, so it matches as it is.)
  A constant c is `.const c` (c : Int), interpreted as castZ K c = 1+1+… (with sign).
  Powers are `pw K a n` (a^n, pw a 0 = 1, pw a (n+1) = pw a n · a).

  Lean 4 core, hand proofs, no axioms.
-/
import W3.DetChain

namespace LibRing
open DetChain

section Defs
variable {R : Type} (K : CRing R)

/-- Subtraction a − b. -/
def sub (a b : R) : R := K.add a (K.neg b)

/-- Power a^n (the same shape as Nat.pow, Int.pow: a^(n+1) = a^n · a, so definitionally equal to `x ^ 3`). -/
def pw (a : R) : Nat → R
  | 0 => K.one
  | n + 1 => K.mul (pw a n) a

/-- The image of a natural number n. -/
def castN : Nat → R
  | 0 => K.zero
  | n + 1 => K.add K.one (castN n)

/-- The image of an integer n. -/
def castZ : Int → R
  | .ofNat n => castN K n
  | .negSucc n => K.neg (castN K (n + 1))

end Defs

/-- Ring expressions. -/
inductive E where
  | var : Nat → E
  | zero : E
  | one : E
  | const : Int → E
  | add : E → E → E
  | mul : E → E → E
  | neg : E → E
  | sub : E → E → E
  | pow : E → Nat → E

section Eval
variable {R : Type} (K : CRing R)

def eval (ρ : Nat → R) : E → R
  | .var i => ρ i
  | .zero => K.zero
  | .one => K.one
  | .const c => castZ K c
  | .add a b => K.add (eval ρ a) (eval ρ b)
  | .mul a b => K.mul (eval ρ a) (eval ρ b)
  | .neg a => K.neg (eval ρ a)
  | .sub a b => sub K (eval ρ a) (eval ρ b)
  | .pow a n => pw K (eval ρ a) n

end Eval

/-! ## Normal form -/

/-- A term: (is it negative, monomial). -/
abbrev T := Bool × List Nat
abbrev P := List T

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

/-- Monomial order first, then sign (false < true). -/
def leT (x y : T) : Bool :=
  (leL x.2 y.2 && !(leL y.2 x.2)) || (leL x.2 y.2 && (!x.1 || y.1))

def insT (x : T) : P → P
  | [] => [x]
  | y :: l => cond (leT x y) (x :: y :: l) (y :: insT x l)

def sortP : P → P
  | [] => []
  | x :: l => insT x (sortP l)


/-! ### Merge sort (cycle 44: instead of insertion sort O(n²); structural recursion with fuel) -/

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
      | y :: ys => cond (leT x y) (x :: mergeF f xs (y :: ys)) (y :: mergeF f (x :: xs) ys)

def msortF : Nat → P → P
  | 0, p => p
  | f + 1, p =>
    match p with
    | [] => []
    | [x] => [x]
    | x :: y :: l => mergeF (l.length + 2) (msortF f (splitP (x :: y :: l)).1) (msortF f (splitP (x :: y :: l)).2)

def msort (p : P) : P := msortF p.length p

def eqL : List Nat → List Nat → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | x :: l, y :: m => Nat.beq x y && eqL l m

/-- Stack cancellation: if the top of the stack is the same monomial with the opposite sign, both are removed. -/
def push (x : T) : P → P
  | [] => [x]
  | y :: l => cond (eqL x.2 y.2 && (x.1 != y.1)) l (x :: y :: l)

def cancel (acc : P) : P → P
  | [] => acc
  | x :: l => cancel (push x acc) l

def negP (p : P) : P := p.map (fun t => (!t.1, t.2))

def mulT (m : T) (q : P) : P := q.map (fun n => (m.1 != n.1, sortN (m.2 ++ n.2)))

def mulP : P → P → P
  | [], _ => []
  | m :: p, q => mulT m q ++ mulP p q

def rep (t : T) : Nat → P
  | 0 => []
  | n + 1 => t :: rep t n

def constP : Int → P
  | .ofNat n => rep (false, []) n
  | .negSucc n => rep (true, []) (n + 1)

def powP (p : P) : Nat → P
  | 0 => [(false, [])]
  | n + 1 => mulP (powP p n) p

def nf0 : E → P
  | .var i => [(false, [i])]
  | .zero => []
  | .one => [(false, [])]
  | .const c => constP c
  | .add a b => nf0 a ++ nf0 b
  | .mul a b => mulP (nf0 a) (nf0 b)
  | .neg a => negP (nf0 a)
  | .sub a b => nf0 a ++ negP (nf0 b)
  | .pow a n => powP (nf0 a) n

/-- Normal form (sort → cancel; cancellation returns the list reversed, so sort once more). -/
def nf (e : E) : P := msort (cancel [] (msort (nf0 e)))

/-! ## Basic ring lemmas -/

section Lemmas
variable {R : Type} (K : CRing R)

theorem add_left_comm' (a b c : R) : K.add a (K.add b c) = K.add b (K.add a c) := by
  rw [← K.add_assoc, K.add_comm a b, K.add_assoc]

theorem mul_left_comm' (a b c : R) : K.mul a (K.mul b c) = K.mul b (K.mul a c) := by
  rw [← K.mul_assoc, K.mul_comm a b, K.mul_assoc]

theorem mul_one' (a : R) : K.mul a K.one = a := by rw [K.mul_comm, K.one_mul]

theorem neg_zero' : K.neg K.zero = K.zero :=
  (neg_unique K K.zero K.zero (K.zero_add _)).symm

theorem neg_add' (a b : R) : K.neg (K.add a b) = K.add (K.neg a) (K.neg b) := by
  have h : K.add (K.add (K.neg a) (K.neg b)) (K.add a b) = K.zero := by
    rw [add_mid4, add_neg', add_neg', K.zero_add]
  exact (neg_unique K _ _ h).symm

theorem mul_neg' (a b : R) : K.mul a (K.neg b) = K.neg (K.mul a b) := by
  rw [K.mul_comm, neg_mul_left, K.mul_comm]

theorem neg_mul_neg' (a b : R) : K.mul (K.neg a) (K.neg b) = K.mul a b := by
  rw [neg_mul_left, mul_neg', neg_neg']

/-- Apply the sign: neg when s = true. -/
def sgn (s : Bool) (a : R) : R := cond s (K.neg a) a

theorem sgn_mul (s t : Bool) (a b : R) : K.mul (sgn K s a) (sgn K t b) = sgn K (s != t) (K.mul a b) := by
  cases s <;> cases t
  · rfl
  · exact mul_neg' K a b
  · exact neg_mul_left K a b
  · exact neg_mul_neg' K a b

theorem sgn_not (s : Bool) (a : R) : sgn K (!s) a = K.neg (sgn K s a) := by
  cases s
  · rfl
  · exact (neg_neg' K a).symm

theorem sgn_cancel (s t : Bool) (a : R) (h : (s != t) = true) : K.add (sgn K s a) (sgn K t a) = K.zero := by
  cases s <;> cases t
  · exact absurd h (by decide)
  · exact K.add_neg a
  · exact add_neg' K a
  · exact absurd h (by decide)

end Lemmas

/-! ## Soundness -/

section Sound
variable {R : Type} (K : CRing R)

def evalM (ρ : Nat → R) : List Nat → R
  | [] => K.one
  | i :: m => K.mul (ρ i) (evalM ρ m)

def evalT (ρ : Nat → R) (t : T) : R := sgn K t.1 (evalM K ρ t.2)

def evalP (ρ : Nat → R) : P → R
  | [] => K.zero
  | t :: p => K.add (evalT K ρ t) (evalP ρ p)

theorem evalM_insN (ρ : Nat → R) (x : Nat) : ∀ m, evalM K ρ (insN x m) = K.mul (ρ x) (evalM K ρ m)
  | [] => rfl
  | y :: l => by
    unfold insN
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
    show K.add (evalT K ρ m) (evalP K ρ (p ++ q)) = K.add (K.add (evalT K ρ m) (evalP K ρ p)) (evalP K ρ q)
    rw [evalP_append ρ p q, K.add_assoc]

theorem evalP_insT (ρ : Nat → R) (x : T) : ∀ p, evalP K ρ (insT x p) = K.add (evalT K ρ x) (evalP K ρ p)
  | [] => rfl
  | y :: l => by
    unfold insT
    cases leT x y with
    | true => rfl
    | false =>
      show K.add (evalT K ρ y) (evalP K ρ (insT x l)) = K.add (evalT K ρ x) (K.add (evalT K ρ y) (evalP K ρ l))
      rw [evalP_insT ρ x l, add_left_comm']

theorem evalP_sortP (ρ : Nat → R) : ∀ p, evalP K ρ (sortP p) = evalP K ρ p
  | [] => rfl
  | x :: l => by
    show evalP K ρ (insT x (sortP l)) = K.add (evalT K ρ x) (evalP K ρ l)
    rw [evalP_insT, evalP_sortP ρ l]


theorem evalP_split (ρ : Nat → R) : ∀ p, K.add (evalP K ρ (splitP p).1) (evalP K ρ (splitP p).2) = evalP K ρ p
  | [] => K.zero_add _
  | [x] => add_zero' K _
  | x :: y :: l => by
    show K.add (K.add (evalT K ρ x) (evalP K ρ (splitP l).1)) (K.add (evalT K ρ y) (evalP K ρ (splitP l).2))
      = K.add (evalT K ρ x) (K.add (evalT K ρ y) (evalP K ρ l))
    rw [← evalP_split ρ l, K.add_assoc, add_left_comm' K (evalP K ρ (splitP l).1) (evalT K ρ y)]

theorem evalP_merge (ρ : Nat → R) : ∀ f a b, evalP K ρ (mergeF f a b) = K.add (evalP K ρ a) (evalP K ρ b)
  | 0, a, b => evalP_append K ρ a b
  | _ + 1, [], b => (K.zero_add _).symm
  | _ + 1, _ :: _, [] => (add_zero' K _).symm
  | f + 1, x :: xs, y :: ys => by
    show evalP K ρ (cond (leT x y) (x :: mergeF f xs (y :: ys)) (y :: mergeF f (x :: xs) ys))
      = K.add (K.add (evalT K ρ x) (evalP K ρ xs)) (K.add (evalT K ρ y) (evalP K ρ ys))
    cases leT x y with
    | true =>
      show K.add (evalT K ρ x) (evalP K ρ (mergeF f xs (y :: ys))) = _
      rw [evalP_merge ρ f xs (y :: ys), K.add_assoc]; rfl
    | false =>
      show K.add (evalT K ρ y) (evalP K ρ (mergeF f (x :: xs) ys)) = _
      rw [evalP_merge ρ f (x :: xs) ys]
      show K.add (evalT K ρ y) (K.add (K.add (evalT K ρ x) (evalP K ρ xs)) (evalP K ρ ys))
        = K.add (K.add (evalT K ρ x) (evalP K ρ xs)) (K.add (evalT K ρ y) (evalP K ρ ys))
      rw [add_left_comm']

theorem evalP_msortF (ρ : Nat → R) : ∀ f p, evalP K ρ (msortF f p) = evalP K ρ p
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | _ + 1, [_] => rfl
  | f + 1, x :: y :: l => by
    show evalP K ρ (mergeF (l.length + 2) (msortF f (splitP (x :: y :: l)).1) (msortF f (splitP (x :: y :: l)).2)) = _
    rw [evalP_merge, evalP_msortF ρ f, evalP_msortF ρ f, evalP_split]

theorem evalP_msort (ρ : Nat → R) (p : P) : evalP K ρ (msort p) = evalP K ρ p := evalP_msortF K ρ _ p

theorem and_true_l {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a
  · exact Bool.noConfusion h
  · rfl

theorem and_true_r {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a
  · exact Bool.noConfusion h
  · exact h

theorem beq_eq' : ∀ x y : Nat, Nat.beq x y = true → x = y
  | 0, 0 => fun _ => rfl
  | 0, _ + 1 => fun h => Bool.noConfusion h
  | _ + 1, 0 => fun h => Bool.noConfusion h
  | x + 1, y + 1 => fun h => congrArg Nat.succ (beq_eq' x y h)

theorem eqL_eq : ∀ a b : List Nat, eqL a b = true → a = b
  | [], [] => fun _ => rfl
  | [], _ :: _ => fun h => Bool.noConfusion h
  | _ :: _, [] => fun h => Bool.noConfusion h
  | x :: l, y :: m => fun h => by
    have h' : (Nat.beq x y && eqL l m) = true := h
    rw [beq_eq' x y (and_true_l h'), eqL_eq l m (and_true_r h')]

theorem evalP_push (ρ : Nat → R) (x : T) : ∀ p, evalP K ρ (push x p) = K.add (evalT K ρ x) (evalP K ρ p)
  | [] => rfl
  | y :: l => by
    show evalP K ρ (cond (eqL x.2 y.2 && (x.1 != y.1)) l (x :: y :: l)) = _
    cases hc : (eqL x.2 y.2 && (x.1 != y.1)) with
    | false => rfl
    | true =>
      show evalP K ρ l = K.add (evalT K ρ x) (K.add (evalT K ρ y) (evalP K ρ l))
      rw [← K.add_assoc]
      show evalP K ρ l = K.add (K.add (sgn K x.1 (evalM K ρ x.2)) (sgn K y.1 (evalM K ρ y.2))) (evalP K ρ l)
      rw [eqL_eq _ _ (and_true_l hc), sgn_cancel K _ _ _ (and_true_r hc), K.zero_add]

theorem evalP_cancel (ρ : Nat → R) : ∀ acc p, evalP K ρ (cancel acc p) = K.add (evalP K ρ acc) (evalP K ρ p)
  | acc, [] => (add_zero' K _).symm
  | acc, x :: l => by
    show evalP K ρ (cancel (push x acc) l) = K.add (evalP K ρ acc) (K.add (evalT K ρ x) (evalP K ρ l))
    rw [evalP_cancel ρ (push x acc) l, evalP_push, K.add_assoc, add_left_comm']

theorem evalP_negP (ρ : Nat → R) : ∀ p, evalP K ρ (negP p) = K.neg (evalP K ρ p)
  | [] => (neg_zero' K).symm
  | t :: p => by
    show K.add (sgn K (!t.1) (evalM K ρ t.2)) (evalP K ρ (negP p)) = K.neg (K.add (evalT K ρ t) (evalP K ρ p))
    rw [sgn_not, evalP_negP ρ p, neg_add']
    rfl

theorem evalP_mulT (ρ : Nat → R) (m : T) : ∀ q, evalP K ρ (mulT m q) = K.mul (evalT K ρ m) (evalP K ρ q)
  | [] => (mul_zero K _).symm
  | n :: q => by
    show K.add (sgn K (m.1 != n.1) (evalM K ρ (sortN (m.2 ++ n.2)))) (evalP K ρ (mulT m q))
      = K.mul (evalT K ρ m) (K.add (evalT K ρ n) (evalP K ρ q))
    rw [evalM_sortN, evalM_append, evalP_mulT ρ m q, K.distrib, ← sgn_mul]
    rfl

theorem evalP_mulP (ρ : Nat → R) : ∀ p q, evalP K ρ (mulP p q) = K.mul (evalP K ρ p) (evalP K ρ q)
  | [], q => (zero_mul' K _).symm
  | m :: p, q => by
    show evalP K ρ (mulT m q ++ mulP p q) = K.mul (K.add (evalT K ρ m) (evalP K ρ p)) (evalP K ρ q)
    rw [evalP_append, evalP_mulT, evalP_mulP ρ p q, right_distrib K]

theorem evalP_rep_false (ρ : Nat → R) : ∀ n, evalP K ρ (rep (false, []) n) = castN K n
  | 0 => rfl
  | n + 1 => by
    show K.add K.one (evalP K ρ (rep (false, []) n)) = K.add K.one (castN K n)
    rw [evalP_rep_false ρ n]

theorem evalP_rep_true (ρ : Nat → R) (n : Nat) : evalP K ρ (rep (true, []) n) = K.neg (castN K n) := by
  have : rep (true, []) n = negP (rep (false, []) n) := by
    induction n with
    | zero => rfl
    | succ n ih => show _ :: _ = _ :: _; rw [ih]; rfl
  rw [this, evalP_negP, evalP_rep_false]

theorem evalP_constP (ρ : Nat → R) : ∀ c, evalP K ρ (constP c) = castZ K c
  | .ofNat n => evalP_rep_false K ρ n
  | .negSucc n => evalP_rep_true K ρ (n + 1)

theorem evalP_powP (ρ : Nat → R) (p : P) : ∀ n, evalP K ρ (powP p n) = pw K (evalP K ρ p) n
  | 0 => by show K.add (K.one) K.zero = K.one; exact add_zero' K _
  | n + 1 => by
    show evalP K ρ (mulP (powP p n) p) = K.mul (pw K (evalP K ρ p) n) (evalP K ρ p)
    rw [evalP_mulP, evalP_powP ρ p n]

theorem eval_nf0 (ρ : Nat → R) : ∀ e, eval K ρ e = evalP K ρ (nf0 e)
  | .var i => by show ρ i = K.add (K.mul (ρ i) K.one) K.zero; rw [add_zero', mul_one']
  | .zero => rfl
  | .one => by show K.one = K.add K.one K.zero; rw [add_zero']
  | .const c => (evalP_constP K ρ c).symm
  | .add a b => by
    show K.add (eval K ρ a) (eval K ρ b) = evalP K ρ (nf0 a ++ nf0 b)
    rw [evalP_append, eval_nf0 ρ a, eval_nf0 ρ b]
  | .mul a b => by
    show K.mul (eval K ρ a) (eval K ρ b) = evalP K ρ (mulP (nf0 a) (nf0 b))
    rw [evalP_mulP, eval_nf0 ρ a, eval_nf0 ρ b]
  | .neg a => by
    show K.neg (eval K ρ a) = evalP K ρ (negP (nf0 a))
    rw [evalP_negP, eval_nf0 ρ a]
  | .sub a b => by
    show K.add (eval K ρ a) (K.neg (eval K ρ b)) = evalP K ρ (nf0 a ++ negP (nf0 b))
    rw [evalP_append, evalP_negP, eval_nf0 ρ a, eval_nf0 ρ b]
  | .pow a n => by
    show pw K (eval K ρ a) n = evalP K ρ (powP (nf0 a) n)
    rw [evalP_powP, eval_nf0 ρ a]

theorem eval_nf (ρ : Nat → R) (e : E) : eval K ρ e = evalP K ρ (nf e) := by
  unfold nf
  rw [evalP_msort, evalP_cancel, evalP_msort, ← eval_nf0]
  exact (K.zero_add _).symm

/-- **Soundness.** Equal normal forms give equal values in every commutative ring. -/
theorem sound (ρ : Nat → R) (a b : E) (h : nf a = nf b) : eval K ρ a = eval K ρ b := by
  rw [eval_nf, eval_nf, h]

/-- Zero test: if the normal form is the empty list, the value is 0. -/
theorem sound_zero (ρ : Nat → R) (a : E) (h : nf a = []) : eval K ρ a = K.zero := by
  rw [eval_nf, h]; rfl

/-- An assignment from a list of variables: ρ i = l[i] (0 if missing). -/
def asg : List R → Nat → R
  | [], _ => K.zero
  | a :: _, 0 => a
  | _ :: l, i + 1 => asg l i

end Sound

/-! ## Tests -/

section Tests
variable {R : Type} (K : CRing R)

/-- (x − y)(x + y) = x² − y². -/
theorem ex1 (x y : R) :
    K.mul (sub K x y) (K.add x y) = sub K (pw K x 2) (pw K y 2) :=
  sound K (asg K [x, y]) (.mul (.sub (.var 0) (.var 1)) (.add (.var 0) (.var 1)))
    (.sub (.pow (.var 0) 2) (.pow (.var 1) 2)) rfl

/-- (x + y)³ = x³ + 3x²y + 3xy² + y³. -/
theorem ex2 (x y : R) :
    pw K (K.add x y) 3 = K.add (K.add (K.add (pw K x 3) (K.mul (castZ K 3) (K.mul (pw K x 2) y)))
      (K.mul (castZ K 3) (K.mul x (pw K y 2)))) (pw K y 3) :=
  sound K (asg K [x, y]) (.pow (.add (.var 0) (.var 1)) 3)
    (.add (.add (.add (.pow (.var 0) 3) (.mul (.const 3) (.mul (.pow (.var 0) 2) (.var 1))))
      (.mul (.const 3) (.mul (.var 0) (.pow (.var 1) 2)))) (.pow (.var 1) 3)) rfl

/-- Brahmagupta–Fibonacci: (a²+b²)(c²+d²) = (ac − bd)² + (ad + bc)². -/
theorem ex3 (a b c d : R) :
    K.mul (K.add (pw K a 2) (pw K b 2)) (K.add (pw K c 2) (pw K d 2))
      = K.add (pw K (sub K (K.mul a c) (K.mul b d)) 2) (pw K (K.add (K.mul a d) (K.mul b c)) 2) :=
  sound K (asg K [a, b, c, d])
    (.mul (.add (.pow (.var 0) 2) (.pow (.var 1) 2)) (.add (.pow (.var 2) 2) (.pow (.var 3) 2)))
    (.add (.pow (.sub (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))) 2)
      (.pow (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) 2)) rfl

/-- Constant cancellation: 2x − 5x + 3x = 0. -/
theorem ex4 (x : R) :
    K.add (sub K (K.mul (castZ K 2) x) (K.mul (castZ K 5) x)) (K.mul (castZ K 3) x) = K.zero :=
  sound_zero K (asg K [x])
    (.add (.sub (.mul (.const 2) (.var 0)) (.mul (.const 5) (.var 0))) (.mul (.const 3) (.var 0))) rfl

end Tests

end LibRing

#print axioms LibRing.sound
#print axioms LibRing.sound_zero
#print axioms LibRing.ex1
#print axioms LibRing.ex2
#print axioms LibRing.ex3
#print axioms LibRing.ex4
