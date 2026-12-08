/-
  lib/Rat.lean — T46 shared library, cycle 74: ℚ is a `=`-based commutative ring (no axioms).

  Over LibRat.Q (reduced fractions):
    addQ, mulQ, negQ, zeroQ, oneQ        defined via normQ (denominator is the product)
    self_norm                            x = normQ x.num x.den
    of_lin                               p = q, X − Y = c·(p − q) ⇒ X = Y        (integer identity using the hypothesis)
    add_norm_l, mul_norm_l, …            operation on normalized inputs = normalization of the raw operation
    ratR : DetChain.CRing Q              all 8 laws (cross-multiplication + lib_int)
  (Third step toward agent3's request for the reals; next are inverses and order.)

  Lean 4 core only, proofs by hand, no axioms.

  (totality copy: add_assoc, zero_add, distrib split Int.ofNat of products first, for the older lib_int
  of this repository.)
-/
import W1.lib.RatBase

namespace LibRat
open LibInt

theorem mul_pos' {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := LibOrd.pos_mul ha hb

theorem of_lin {p q X Y c : Int} (h : p = q) (e : X - Y = c * (p - q)) : X = Y := by
  calc X = (X - Y) + Y := by lib_int
    _ = c * (p - q) + Y := by rw [e]
    _ = c * (q - q) + Y := by rw [h]
    _ = Y := by lib_int

def addQ (x y : Q) : Q := normQ (x.num * Int.ofNat y.den + y.num * Int.ofNat x.den) (x.den * y.den) (mul_pos' x.den_pos y.den_pos)
def mulQ (x y : Q) : Q := normQ (x.num * y.num) (x.den * y.den) (mul_pos' x.den_pos y.den_pos)
def negQ (x : Q) : Q := normQ (-x.num) x.den x.den_pos
def zeroQ : Q := normQ 0 1 (Nat.succ_le_succ (Nat.zero_le 0))
def oneQ : Q := normQ 1 1 (Nat.succ_le_succ (Nat.zero_le 0))

theorem self_norm (x : Q) : x = normQ x.num x.den x.den_pos := by
  have c := normQ_cross x.num x.den x.den_pos
  have ⟨u1, u2⟩ := red_unique x.num (normQ x.num x.den x.den_pos).num x.den (normQ x.num x.den x.den_pos).den
    x.den_pos (normQ x.num x.den x.den_pos).den_pos x.red (normQ x.num x.den x.den_pos).red c
  exact Q_ext u1 u2

theorem of_lin2 {p1 q1 p2 q2 X Y c1 c2 : Int} (h1 : p1 = q1) (h2 : p2 = q2)
    (e : X - Y = c1 * (p1 - q1) + c2 * (p2 - q2)) : X = Y := by
  calc X = (X - Y) + Y := by lib_int
    _ = c1 * (p1 - q1) + c2 * (p2 - q2) + Y := by rw [e]
    _ = c1 * (q1 - q1) + c2 * (q2 - q2) + Y := by rw [h1, h2]
    _ = Y := by lib_int

/-- Addition with both inputs normalized. -/
theorem add_nn (a c : Int) (b d : Nat) (hb : 0 < b) (hd : 0 < d) :
    addQ (normQ a b hb) (normQ c d hd) = normQ (a * Int.ofNat d + c * Int.ofNat b) (b * d) (mul_pos' hb hd) := by
  unfold addQ
  apply (normQ_eq_iff _ _ _ _ _ _).2
  have cu := normQ_cross a b hb
  have cv := normQ_cross c d hd
  generalize normQ a b hb = u at cu ⊢
  generalize normQ c d hd = v at cv ⊢
  show (u.num * Int.ofNat v.den + v.num * Int.ofNat u.den) * (Int.ofNat b * Int.ofNat d)
    = (a * Int.ofNat d + c * Int.ofNat b) * (Int.ofNat u.den * Int.ofNat v.den)
  apply of_lin2 cu cv (c1 := -(Int.ofNat v.den * Int.ofNat d)) (c2 := -(Int.ofNat u.den * Int.ofNat b))
  lib_int

/-- Multiplication with both inputs normalized. -/
theorem mul_nn (a c : Int) (b d : Nat) (hb : 0 < b) (hd : 0 < d) :
    mulQ (normQ a b hb) (normQ c d hd) = normQ (a * c) (b * d) (mul_pos' hb hd) := by
  unfold mulQ
  apply (normQ_eq_iff _ _ _ _ _ _).2
  have cu := normQ_cross a b hb
  have cv := normQ_cross c d hd
  generalize normQ a b hb = u at cu ⊢
  generalize normQ c d hd = v at cv ⊢
  show (u.num * v.num) * (Int.ofNat b * Int.ofNat d) = (a * c) * (Int.ofNat u.den * Int.ofNat v.den)
  apply of_lin2 cu cv (c1 := -(v.num * Int.ofNat d)) (c2 := -(a * Int.ofNat u.den))
  lib_int

theorem neg_n (a : Int) (b : Nat) (hb : 0 < b) : negQ (normQ a b hb) = normQ (-a) b hb := by
  unfold negQ
  apply (normQ_eq_iff _ _ _ _ _ _).2
  have cu := normQ_cross a b hb
  generalize normQ a b hb = u at cu ⊢
  show -u.num * Int.ofNat b = -a * Int.ofNat u.den
  apply of_lin cu (c := 1)
  lib_int

/-- (totality copy, for the older lib_int here) Int.ofNat of a product is the product, definitionally. -/
theorem ofNat_mul_split (a b : Nat) : Int.ofNat (a * b) = Int.ofNat a * Int.ofNat b := rfl

/-- (totality copy) Int.ofNat 1 is the numeral 1. -/
theorem ofNat_one_eq : Int.ofNat 1 = 1 := rfl

/-- The laws (first on normalized inputs, then for any input via self_norm). -/
def ratR : DetChain.CRing Q where
  add := addQ
  mul := mulQ
  neg := negQ
  zero := zeroQ
  one := oneQ
  add_assoc x y z := by
    rw [self_norm x, self_norm y, self_norm z]
    show addQ (addQ (normQ _ _ _) (normQ _ _ _)) (normQ _ _ _) = addQ (normQ _ _ _) (addQ (normQ _ _ _) (normQ _ _ _))
    rw [add_nn, add_nn, add_nn, add_nn]; apply (normQ_eq_iff _ _ _ _ _ _).2
    show _ * (Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat z.den)) = _ * (Int.ofNat x.den * Int.ofNat y.den * Int.ofNat z.den)
    (repeat rw [ofNat_mul_split]) <;> (repeat rw [ofNat_one_eq]) <;> lib_int
  add_comm x y := by
    rw [self_norm x, self_norm y, add_nn, add_nn]; apply (normQ_eq_iff _ _ _ _ _ _).2
    show _ * (Int.ofNat y.den * Int.ofNat x.den) = _ * (Int.ofNat x.den * Int.ofNat y.den)
    lib_int
  zero_add x := by
    show addQ (normQ 0 1 _) x = x
    conv => lhs; rw [self_norm x]
    rw [add_nn]
    conv => rhs; rw [self_norm x]
    apply (normQ_eq_iff _ _ _ _ _ _).2
    show _ * Int.ofNat x.den = _ * (1 * Int.ofNat x.den)
    (repeat rw [ofNat_mul_split]) <;> (repeat rw [ofNat_one_eq]) <;> lib_int
  add_neg x := by
    rw [self_norm x]
    show addQ (normQ _ _ _) (negQ (normQ _ _ _)) = normQ 0 1 _
    rw [neg_n, add_nn]; apply (normQ_eq_iff _ _ _ _ _ _).2
    show _ * 1 = 0 * (Int.ofNat x.den * Int.ofNat x.den)
    lib_int
  mul_assoc x y z := by
    rw [self_norm x, self_norm y, self_norm z]
    show mulQ (mulQ (normQ _ _ _) (normQ _ _ _)) (normQ _ _ _) = mulQ (normQ _ _ _) (mulQ (normQ _ _ _) (normQ _ _ _))
    rw [mul_nn, mul_nn, mul_nn, mul_nn]; apply (normQ_eq_iff _ _ _ _ _ _).2
    show _ * (Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat z.den)) = _ * (Int.ofNat x.den * Int.ofNat y.den * Int.ofNat z.den)
    lib_int
  mul_comm x y := by
    rw [self_norm x, self_norm y, mul_nn, mul_nn]; apply (normQ_eq_iff _ _ _ _ _ _).2
    show _ * (Int.ofNat y.den * Int.ofNat x.den) = _ * (Int.ofNat x.den * Int.ofNat y.den)
    lib_int
  one_mul x := by
    show mulQ (normQ 1 1 _) x = x
    conv => lhs; rw [self_norm x]
    rw [mul_nn]
    conv => rhs; rw [self_norm x]
    apply (normQ_eq_iff _ _ _ _ _ _).2
    show _ * Int.ofNat x.den = _ * (1 * Int.ofNat x.den)
    lib_int
  distrib x y z := by
    rw [self_norm x, self_norm y, self_norm z]
    show mulQ (normQ _ _ _) (addQ (normQ _ _ _) (normQ _ _ _)) = addQ (mulQ (normQ _ _ _) (normQ _ _ _)) (mulQ (normQ _ _ _) (normQ _ _ _))
    rw [add_nn, mul_nn, mul_nn, mul_nn, add_nn]; apply (normQ_eq_iff _ _ _ _ _ _).2
    show _ * (Int.ofNat x.den * Int.ofNat y.den * (Int.ofNat x.den * Int.ofNat z.den))
      = _ * (Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat z.den))
    (repeat rw [ofNat_mul_split]) <;> (repeat rw [ofNat_one_eq]) <;> lib_int

end LibRat

#print axioms LibRat.self_norm
#print axioms LibRat.add_nn
#print axioms LibRat.mul_nn
#print axioms LibRat.ofNat_mul_split
#print axioms LibRat.ofNat_one_eq
#print axioms LibRat.ratR
