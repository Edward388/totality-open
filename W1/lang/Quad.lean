/-
  lang/Quad — T43, cycle 63: the quadratic extension R[√n] of a commutative ring, and Frobenius on 𝔽_p[√n].

  For a commutative ring K and n ∈ K, pairs (a, b) = a + b√n form a commutative ring (quad K n):
    (a, b)(c, d) = (ac + n bd, ad + bc).
    quad                the ring structure (all laws componentwise, lib_ring)
    qconj, qnorm        conjugation a − b√n and norm a² − n b²
    norm_mul            N(xy) = N(x) N(y)
    conj_mul            conj(xy) = conj(x) conj(y)
    sqrt_pow            (√n)^(2j+1) = n^j √n
  For K = 𝔽_p and n a non-residue (n^((p−1)/2) = −1), 𝔽_p[√n] = 𝔽_{p²} and
    frob_sqrt           (√n)^p = −√n
  (with Frobenius.frob_add: (a + b√n)^p = a + b (√n)^p = conj(a + b√n)) — the Frobenius of 𝔽_{p²}/𝔽_p is conjugation,
  the GL1 Artin map of the unramified quadratic extension; point counts of curves over 𝔽_{p²} come next.

  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import W1.lib.RingTac
import W1.lang.Frobenius

namespace Quad

variable {R : Type} (K : DetChain.CRing R) (n : R)

def qmul (x y : R × R) : R × R := (K.add (K.mul x.1 y.1) (K.mul n (K.mul x.2 y.2)), K.add (K.mul x.1 y.2) (K.mul x.2 y.1))

theorem qmul_assoc (a b c : R × R) : qmul K n (qmul K n a b) c = qmul K n a (qmul K n b c) := by
  apply Prod.ext
  · show K.add (K.mul (K.add (K.mul a.1 b.1) (K.mul n (K.mul a.2 b.2))) c.1) (K.mul n (K.mul (K.add (K.mul a.1 b.2) (K.mul a.2 b.1)) c.2)) = K.add (K.mul a.1 (K.add (K.mul b.1 c.1) (K.mul n (K.mul b.2 c.2)))) (K.mul n (K.mul a.2 (K.add (K.mul b.1 c.2) (K.mul b.2 c.1))))
    lib_ring
  · show K.add (K.mul (K.add (K.mul a.1 b.1) (K.mul n (K.mul a.2 b.2))) c.2) (K.mul (K.add (K.mul a.1 b.2) (K.mul a.2 b.1)) c.1) = K.add (K.mul a.1 (K.add (K.mul b.1 c.2) (K.mul b.2 c.1))) (K.mul a.2 (K.add (K.mul b.1 c.1) (K.mul n (K.mul b.2 c.2))))
    lib_ring

theorem qmul_comm (a b : R × R) : qmul K n a b = qmul K n b a := by
  apply Prod.ext
  · show K.add (K.mul a.1 b.1) (K.mul n (K.mul a.2 b.2)) = K.add (K.mul b.1 a.1) (K.mul n (K.mul b.2 a.2))
    lib_ring
  · show K.add (K.mul a.1 b.2) (K.mul a.2 b.1) = K.add (K.mul b.1 a.2) (K.mul b.2 a.1)
    lib_ring

theorem qone_mul (a : R × R) : qmul K n (K.one, K.zero) a = a := by
  apply Prod.ext
  · show K.add (K.mul K.one a.1) (K.mul n (K.mul K.zero a.2)) = a.1
    lib_ring
  · show K.add (K.mul K.one a.2) (K.mul K.zero a.1) = a.2
    lib_ring

theorem qdistrib (a b c : R × R) :
    qmul K n a (K.add b.1 c.1, K.add b.2 c.2) = (K.add (qmul K n a b).1 (qmul K n a c).1, K.add (qmul K n a b).2 (qmul K n a c).2) := by
  apply Prod.ext
  · show K.add (K.mul a.1 (K.add b.1 c.1)) (K.mul n (K.mul a.2 (K.add b.2 c.2))) = K.add (K.add (K.mul a.1 b.1) (K.mul n (K.mul a.2 b.2))) (K.add (K.mul a.1 c.1) (K.mul n (K.mul a.2 c.2)))
    lib_ring
  · show K.add (K.mul a.1 (K.add b.2 c.2)) (K.mul a.2 (K.add b.1 c.1)) = K.add (K.add (K.mul a.1 b.2) (K.mul a.2 b.1)) (K.add (K.mul a.1 c.2) (K.mul a.2 c.1))
    lib_ring

def quad : DetChain.CRing (R × R) where
  add := fun x y => (K.add x.1 y.1, K.add x.2 y.2)
  mul := qmul K n
  neg := fun x => (K.neg x.1, K.neg x.2)
  zero := (K.zero, K.zero)
  one := (K.one, K.zero)
  add_assoc := fun _ _ _ => Prod.ext (K.add_assoc _ _ _) (K.add_assoc _ _ _)
  add_comm := fun _ _ => Prod.ext (K.add_comm _ _) (K.add_comm _ _)
  zero_add := fun _ => Prod.ext (K.zero_add _) (K.zero_add _)
  add_neg := fun _ => Prod.ext (K.add_neg _) (K.add_neg _)
  mul_assoc := qmul_assoc K n
  mul_comm := qmul_comm K n
  one_mul := qone_mul K n
  distrib := qdistrib K n

def qconj (x : R × R) : R × R := (x.1, K.neg x.2)
def qnorm (x : R × R) : R := K.add (K.mul x.1 x.1) (K.neg (K.mul n (K.mul x.2 x.2)))

theorem norm_mul (x y : R × R) : qnorm K n ((quad K n).mul x y) = K.mul (qnorm K n x) (qnorm K n y) := by
  show K.add (K.mul (K.add (K.mul x.1 y.1) (K.mul n (K.mul x.2 y.2))) (K.add (K.mul x.1 y.1) (K.mul n (K.mul x.2 y.2))))
      (K.neg (K.mul n (K.mul (K.add (K.mul x.1 y.2) (K.mul x.2 y.1)) (K.add (K.mul x.1 y.2) (K.mul x.2 y.1)))))
    = K.mul (K.add (K.mul x.1 x.1) (K.neg (K.mul n (K.mul x.2 x.2)))) (K.add (K.mul y.1 y.1) (K.neg (K.mul n (K.mul y.2 y.2))))
  lib_ring

theorem conj_mul (x y : R × R) : qconj K ((quad K n).mul x y) = (quad K n).mul (qconj K x) (qconj K y) := by
  apply Prod.ext
  · show K.add (K.mul x.1 y.1) (K.mul n (K.mul x.2 y.2)) = K.add (K.mul x.1 y.1) (K.mul n (K.mul (K.neg x.2) (K.neg y.2)))
    lib_ring
  · show K.neg (K.add (K.mul x.1 y.2) (K.mul x.2 y.1)) = K.add (K.mul x.1 (K.neg y.2)) (K.mul (K.neg x.2) y.1)
    lib_ring

theorem mul_self_norm (x : R × R) : (quad K n).mul x (qconj K x) = (qnorm K n x, K.zero) := by
  apply Prod.ext
  · show K.add (K.mul x.1 x.1) (K.mul n (K.mul x.2 (K.neg x.2))) = K.add (K.mul x.1 x.1) (K.neg (K.mul n (K.mul x.2 x.2)))
    lib_ring
  · show K.add (K.mul x.1 (K.neg x.2)) (K.mul x.2 x.1) = K.zero
    lib_ring

/-- `(√n)^(2j+1) = n^j √n`. -/
theorem sqrt_pow : ∀ j, Frobenius.pw (quad K n) (K.zero, K.one) (2 * j + 1) = (K.zero, Frobenius.pw K n j)
  | 0 => by
    apply Prod.ext
    · show K.add (K.mul K.one K.zero) (K.mul n (K.mul K.zero K.one)) = K.zero
      lib_ring
    · show K.add (K.mul K.one K.one) (K.mul K.zero K.zero) = K.one
      lib_ring
  | j + 1 => by
    show qmul K n (qmul K n (Frobenius.pw (quad K n) (K.zero, K.one) (2 * j + 1)) (K.zero, K.one)) (K.zero, K.one) = _
    rw [sqrt_pow j]
    apply Prod.ext
    · show K.add (K.mul (K.add (K.mul K.zero K.zero) (K.mul n (K.mul (Frobenius.pw K n j) K.one))) K.zero) (K.mul n (K.mul (K.add (K.mul K.zero K.one) (K.mul (Frobenius.pw K n j) K.zero)) K.one)) = K.zero
      lib_ring
    · show K.add (K.mul (K.add (K.mul K.zero K.zero) (K.mul n (K.mul (Frobenius.pw K n j) K.one))) K.one) (K.mul (K.add (K.mul K.zero K.one) (K.mul (Frobenius.pw K n j) K.zero)) K.zero) = K.mul (Frobenius.pw K n j) n
      lib_ring

/-- **(√n)^p = −√n** when n^((p−1)/2) = −1 (p = 2j + 1). -/
theorem frob_sqrt (j : Nat) (hn : Frobenius.pw K n j = K.neg K.one) :
    Frobenius.pw (quad K n) (K.zero, K.one) (2 * j + 1) = (quad K n).neg (K.zero, K.one) := by
  rw [sqrt_pow, hn]
  apply Prod.ext
  · show K.zero = K.neg K.zero
    lib_ring
  · rfl

end Quad

#print axioms Quad.quad
#print axioms Quad.qmul_assoc
#print axioms Quad.qmul_comm
#print axioms Quad.qone_mul
#print axioms Quad.qdistrib
#print axioms Quad.norm_mul
#print axioms Quad.conj_mul
#print axioms Quad.mul_self_norm
#print axioms Quad.sqrt_pow
#print axioms Quad.frob_sqrt
