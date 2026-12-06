/-
  lib/CauchySeq.lean — T46 shared library, cycle 76: Cauchy sequences over an ordered field and the equivalence ≈ (the fifth step toward the reals).

  Over any ordered field (K, P, F : LibOF.OF K P) (ℚ is LibRat.ratOF):
    PosE e                    0 < e  (nn e ∧ e ≠ 0)
    Close e a b               |a − b| ≤ e   (without absolute value: a − b ≤ e ∧ b − a ≤ e)
    close_tri, close_add, close_neg
    half e, half_add, half_pos  e/2 (2 ≠ 0 follows from e > 0)
    Cauchy s, Eqv s t         Cauchy sequence, same limit (s ≈ t)
    eqv_refl/symm/trans       ≈ is an equivalence relation
    cauchy_add/neg/const, eqv_add, eqv_neg     addition and sign preserve Cauchy and respect ≈
  (agent3's request: an `=`-based CRing needs a quotient (an axiom), so the laws are given up to ≈. Next: multiplication (bounded), completeness.)

  Lean 4 core, hand proofs, no axioms.
-/
import W3.lib.OField
import W3.lib.Gronwall
import W3.lib.RatField

namespace LibCauchy
open DetChain LibRing LibCS LibGron

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P)

def PosE (e : R) : Prop := P.nn e ∧ e ≠ K.zero

def Close (e a b : R) : Prop := le K P (sub K a b) e ∧ le K P (sub K b a) e

theorem close_refl {e : R} (he : P.nn e) (a : R) : Close K P e a a := by
  have : le K P (sub K a a) e := by
    unfold le; rw [show sub K e (sub K a a) = e by lib_ring]; exact he
  exact ⟨this, this⟩

theorem close_symm {e a b : R} (h : Close K P e a b) : Close K P e b a := ⟨h.2, h.1⟩

theorem close_tri {e e' a b c : R} (h1 : Close K P e a b) (h2 : Close K P e' b c) :
    Close K P (K.add e e') a c := by
  constructor
  · rw [show sub K a c = K.add (sub K a b) (sub K b c) by lib_ring]; exact le_add2 K P h1.1 h2.1
  · rw [show sub K c a = K.add (sub K b a) (sub K c b) by lib_ring]; exact le_add2 K P h1.2 h2.2

theorem close_add {e e' a b c d : R} (h1 : Close K P e a b) (h2 : Close K P e' c d) :
    Close K P (K.add e e') (K.add a c) (K.add b d) := by
  constructor
  · rw [show sub K (K.add a c) (K.add b d) = K.add (sub K a b) (sub K c d) by lib_ring]; exact le_add2 K P h1.1 h2.1
  · rw [show sub K (K.add b d) (K.add a c) = K.add (sub K b a) (sub K d c) by lib_ring]; exact le_add2 K P h1.2 h2.2

theorem close_neg {e a b : R} (h : Close K P e a b) : Close K P e (K.neg a) (K.neg b) := by
  constructor
  · rw [show sub K (K.neg a) (K.neg b) = sub K b a by lib_ring]; exact h.2
  · rw [show sub K (K.neg b) (K.neg a) = sub K a b by lib_ring]; exact h.1

/-! ## Half -/

def two : R := K.add K.one K.one

include F in
/-- If e > 0 then 2 ≠ 0. -/
theorem two_ne {e : R} (he : PosE K P e) : two K ≠ K.zero := by
  intro h
  have h' : K.add K.one K.one = K.zero := h
  have hn : K.neg K.one = K.one := by
    calc K.neg K.one = K.add K.one (K.neg (K.add K.one K.one)) := by lib_ring
      _ = K.add K.one (K.neg K.zero) := by rw [h']
      _ = K.one := by lib_ring
  have n1 := LibOF.nn_one K P
  have n2 : P.nn (K.neg K.one) := by rw [hn]; exact n1
  have z := F.antisymm K.one n1 n2
  apply he.2
  calc e = K.mul e K.one := by lib_ring
    _ = K.mul e K.zero := by rw [z]
    _ = K.zero := by lib_ring

def half (e : R) : R := K.mul e (F.inv (two K))

theorem half_add {e : R} (he : PosE K P e) : K.add (half K P F e) (half K P F e) = e := by
  unfold half
  rw [show K.add (K.mul e (F.inv (two K))) (K.mul e (F.inv (two K))) = K.mul e (K.mul (two K) (F.inv (two K))) from (by unfold two; lib_ring),
    F.mul_inv _ (two_ne K P F he)]
  lib_ring

theorem half_pos {e : R} (he : PosE K P e) : PosE K P (half K P F e) := by
  have h2 := two_ne K P F he
  have n2 : P.nn (two K) := P.nn_add _ _ (LibOF.nn_one K P) (LibOF.nn_one K P)
  refine ⟨P.nn_mul _ _ he.1 (LibOF.nn_inv K P F _ n2 h2), ?_⟩
  intro h
  apply he.2
  calc e = K.mul e (K.mul (two K) (F.inv (two K))) := by rw [F.mul_inv _ h2]; lib_ring
    _ = K.mul (half K P F e) (two K) := by unfold half; lib_ring
    _ = K.mul K.zero (two K) := by rw [h]
    _ = K.zero := by lib_ring

/-! ## Cauchy sequences and ≈ -/

def Cauchy (s : Nat → R) : Prop :=
  ∀ e, PosE K P e → ∃ N, ∀ m n, N ≤ m → N ≤ n → Close K P e (s m) (s n)

def Eqv (s t : Nat → R) : Prop :=
  ∀ e, PosE K P e → ∃ N, ∀ n, N ≤ n → Close K P e (s n) (t n)

theorem le_l {a b n : Nat} (h : a + b ≤ n) : a ≤ n := Nat.le_trans (Nat.le_add_right a b) h
theorem le_r {a b n : Nat} (h : a + b ≤ n) : b ≤ n :=
  Nat.le_trans (by rw [show a + b = b + a by lib_nat]; exact Nat.le_add_right b a) h

theorem eqv_refl (s : Nat → R) : Eqv K P s s := fun _ he => ⟨0, fun n _ => close_refl K P he.1 (s n)⟩

theorem eqv_symm {s t : Nat → R} (h : Eqv K P s t) : Eqv K P t s := fun e he =>
  let ⟨N, hN⟩ := h e he
  ⟨N, fun n hn => close_symm K P (hN n hn)⟩

include F in
theorem eqv_trans {s t u : Nat → R} (h1 : Eqv K P s t) (h2 : Eqv K P t u) : Eqv K P s u := by
  intro e he
  have hh := half_pos K P F he
  obtain ⟨N1, h1N⟩ := h1 _ hh
  obtain ⟨N2, h2N⟩ := h2 _ hh
  refine ⟨N1 + N2, fun n hn => ?_⟩
  have := close_tri K P (h1N n (le_l hn)) (h2N n (le_r hn))
  rw [half_add K P F he] at this; exact this

/-! ## Addition, sign, constants -/

def addS (s t : Nat → R) : Nat → R := fun n => K.add (s n) (t n)
def negS (s : Nat → R) : Nat → R := fun n => K.neg (s n)
def constS (a : R) : Nat → R := fun _ => a

theorem cauchy_const (a : R) : Cauchy K P (constS a) := fun _ he => ⟨0, fun _ _ _ _ => close_refl K P he.1 a⟩

include F in
theorem cauchy_add {s t : Nat → R} (hs : Cauchy K P s) (ht : Cauchy K P t) : Cauchy K P (addS K s t) := by
  intro e he
  have hh := half_pos K P F he
  obtain ⟨N1, h1⟩ := hs _ hh
  obtain ⟨N2, h2⟩ := ht _ hh
  refine ⟨N1 + N2, fun m n hm hn => ?_⟩
  have := close_add K P (h1 m n (le_l hm) (le_l hn)) (h2 m n (le_r hm) (le_r hn))
  rw [half_add K P F he] at this; exact this

theorem cauchy_neg {s : Nat → R} (hs : Cauchy K P s) : Cauchy K P (negS K s) := fun e he =>
  let ⟨N, h⟩ := hs e he
  ⟨N, fun m n hm hn => close_neg K P (h m n hm hn)⟩

include F in
theorem eqv_add {s s' t t' : Nat → R} (hs : Eqv K P s s') (ht : Eqv K P t t') :
    Eqv K P (addS K s t) (addS K s' t') := by
  intro e he
  have hh := half_pos K P F he
  obtain ⟨N1, h1⟩ := hs _ hh
  obtain ⟨N2, h2⟩ := ht _ hh
  refine ⟨N1 + N2, fun n hn => ?_⟩
  have := close_add K P (h1 n (le_l hn)) (h2 n (le_r hn))
  rw [half_add K P F he] at this; exact this

theorem eqv_neg {s s' : Nat → R} (hs : Eqv K P s s') : Eqv K P (negS K s) (negS K s') := fun e he =>
  let ⟨N, h⟩ := hs e he
  ⟨N, fun n hn => close_neg K P (h n hn)⟩

/-- s + (−s) ≈ 0. -/
theorem eqv_add_neg (s : Nat → R) : Eqv K P (addS K s (negS K s)) (constS K.zero) := fun e he =>
  ⟨0, fun n _ => by
    show Close K P e (K.add (s n) (K.neg (s n))) K.zero
    rw [show K.add (s n) (K.neg (s n)) = K.zero by lib_ring]; exact close_refl K P he.1 _⟩

end LibCauchy

/-- Test: in ℚ. -/
example : LibCauchy.Cauchy LibRat.ratR LibRat.ratPos (LibCauchy.constS LibRat.oneQ) :=
  LibCauchy.cauchy_const _ _ _

#print axioms LibCauchy.two_ne
#print axioms LibCauchy.half_add
#print axioms LibCauchy.half_pos
#print axioms LibCauchy.eqv_trans
#print axioms LibCauchy.cauchy_add
#print axioms LibCauchy.eqv_add
#print axioms LibCauchy.eqv_add_neg
