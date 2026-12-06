/-
  lang/Cyclo3 — G2 (T43): the ring K[ω] = K[x]/(x² + x + 1) over any commutative ring K.
  a + bω as pairs (a, b); ω² = −1 − ω:  (a + bω)(c + dω) = (ac − bd) + (ad + bc − bd)ω.
    c3mul, c3_assoc, c3_comm, c3_one, c3_distrib, cyc3
  For K = ℤ this is ℤ[ω], the ring of the cubic characters and of the cubic Jacobi sums (G2); for K = 𝔽_q it carries the cube roots
  of unity when q ≡ 2 (mod 3).
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import W1.lib.RingTac

namespace Cyclo3

variable {R : Type} (K : DetChain.CRing R)

def c3mul (x y : R × R) : R × R :=
  (K.add (K.mul x.1 y.1) (K.neg (K.mul x.2 y.2)), K.add (K.add (K.mul x.1 y.2) (K.mul x.2 y.1)) (K.neg (K.mul x.2 y.2)))

theorem c3_assoc (a b e : R × R) : c3mul K (c3mul K a b) e = c3mul K a (c3mul K b e) := by
  apply Prod.ext
  · show (K.add ((K.mul ((K.add ((K.mul (a.1) (b.1))) ((K.neg ((K.mul (a.2) (b.2))))))) (e.1))) ((K.neg ((K.mul ((K.add ((K.add ((K.mul (a.1) (b.2))) ((K.mul (a.2) (b.1))))) ((K.neg ((K.mul (a.2) (b.2))))))) (e.2)))))) = (K.add ((K.mul (a.1) ((K.add ((K.mul (b.1) (e.1))) ((K.neg ((K.mul (b.2) (e.2))))))))) ((K.neg ((K.mul (a.2) ((K.add ((K.add ((K.mul (b.1) (e.2))) ((K.mul (b.2) (e.1))))) ((K.neg ((K.mul (b.2) (e.2))))))))))))
    lib_ring
  · show (K.add ((K.add ((K.mul ((K.add ((K.mul (a.1) (b.1))) ((K.neg ((K.mul (a.2) (b.2))))))) (e.2))) ((K.mul ((K.add ((K.add ((K.mul (a.1) (b.2))) ((K.mul (a.2) (b.1))))) ((K.neg ((K.mul (a.2) (b.2))))))) (e.1))))) ((K.neg ((K.mul ((K.add ((K.add ((K.mul (a.1) (b.2))) ((K.mul (a.2) (b.1))))) ((K.neg ((K.mul (a.2) (b.2))))))) (e.2)))))) = (K.add ((K.add ((K.mul (a.1) ((K.add ((K.add ((K.mul (b.1) (e.2))) ((K.mul (b.2) (e.1))))) ((K.neg ((K.mul (b.2) (e.2))))))))) ((K.mul (a.2) ((K.add ((K.mul (b.1) (e.1))) ((K.neg ((K.mul (b.2) (e.2))))))))))) ((K.neg ((K.mul (a.2) ((K.add ((K.add ((K.mul (b.1) (e.2))) ((K.mul (b.2) (e.1))))) ((K.neg ((K.mul (b.2) (e.2))))))))))))
    lib_ring

theorem c3_comm (a b : R × R) : c3mul K a b = c3mul K b a := by
  apply Prod.ext
  · show (K.add ((K.mul (a.1) (b.1))) ((K.neg ((K.mul (a.2) (b.2)))))) = (K.add ((K.mul (b.1) (a.1))) ((K.neg ((K.mul (b.2) (a.2))))))
    lib_ring
  · show (K.add ((K.add ((K.mul (a.1) (b.2))) ((K.mul (a.2) (b.1))))) ((K.neg ((K.mul (a.2) (b.2)))))) = (K.add ((K.add ((K.mul (b.1) (a.2))) ((K.mul (b.2) (a.1))))) ((K.neg ((K.mul (b.2) (a.2))))))
    lib_ring

theorem c3_one (a : R × R) : c3mul K (K.one, K.zero) a = a := by
  apply Prod.ext
  · show (K.add ((K.mul (K.one) (a.1))) ((K.neg ((K.mul (K.zero) (a.2)))))) = a.1
    lib_ring
  · show (K.add ((K.add ((K.mul (K.one) (a.2))) ((K.mul (K.zero) (a.1))))) ((K.neg ((K.mul (K.zero) (a.2)))))) = a.2
    lib_ring

theorem c3_distrib (a b e : R × R) :
    c3mul K a (K.add b.1 e.1, K.add b.2 e.2) = (K.add (c3mul K a b).1 (c3mul K a e).1, K.add (c3mul K a b).2 (c3mul K a e).2) := by
  apply Prod.ext
  · show (K.add ((K.mul (a.1) ((K.add (b.1) (e.1))))) ((K.neg ((K.mul (a.2) ((K.add (b.2) (e.2)))))))) = (K.add ((K.add ((K.mul (a.1) (b.1))) ((K.neg ((K.mul (a.2) (b.2))))))) ((K.add ((K.mul (a.1) (e.1))) ((K.neg ((K.mul (a.2) (e.2))))))))
    lib_ring
  · show (K.add ((K.add ((K.mul (a.1) ((K.add (b.2) (e.2))))) ((K.mul (a.2) ((K.add (b.1) (e.1))))))) ((K.neg ((K.mul (a.2) ((K.add (b.2) (e.2)))))))) = (K.add ((K.add ((K.add ((K.mul (a.1) (b.2))) ((K.mul (a.2) (b.1))))) ((K.neg ((K.mul (a.2) (b.2))))))) ((K.add ((K.add ((K.mul (a.1) (e.2))) ((K.mul (a.2) (e.1))))) ((K.neg ((K.mul (a.2) (e.2))))))))
    lib_ring

/-- **K[ω] as a commutative ring.** -/
def cyc3 : DetChain.CRing (R × R) where
  add := fun x y => (K.add x.1 y.1, K.add x.2 y.2)
  mul := c3mul K
  neg := fun x => (K.neg x.1, K.neg x.2)
  zero := (K.zero, K.zero)
  one := (K.one, K.zero)
  add_assoc := fun a b c => by
    apply Prod.ext
    · exact K.add_assoc a.1 b.1 c.1
    · exact K.add_assoc a.2 b.2 c.2
  add_comm := fun a b => by
    apply Prod.ext
    · exact K.add_comm a.1 b.1
    · exact K.add_comm a.2 b.2
  zero_add := fun a => by
    apply Prod.ext
    · exact K.zero_add a.1
    · exact K.zero_add a.2
  add_neg := fun a => by
    apply Prod.ext
    · exact K.add_neg a.1
    · exact K.add_neg a.2
  mul_assoc := c3_assoc K
  mul_comm := c3_comm K
  one_mul := c3_one K
  distrib := c3_distrib K

end Cyclo3

#print axioms Cyclo3.c3_assoc
#print axioms Cyclo3.c3_comm
#print axioms Cyclo3.c3_one
#print axioms Cyclo3.c3_distrib
#print axioms Cyclo3.cyc3
