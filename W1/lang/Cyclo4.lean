/-
  lang/Cyclo4 — G2 (T43): the ring K[i] = K[x]/(x² + 1) over any commutative ring K.
  a + bi as pairs (a, b):  (a + bi)(c + di) = (ac − bd) + (ad + bc)i.
    c4mul, c4_assoc, c4_comm, c4_one, c4_distrib, cyc4
  For K = ℤ this is ℤ[i], the ring of the quartic characters and Jacobi sums; for K = 𝔽_q it carries i when q ≡ 3 (mod 4).
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import W1.lib.RingTac

namespace Cyclo4

variable {R : Type} (K : DetChain.CRing R)

def c4mul (x y : R × R) : R × R :=
  (K.add (K.mul x.1 y.1) (K.neg (K.mul x.2 y.2)), K.add (K.mul x.1 y.2) (K.mul x.2 y.1))

theorem c4_assoc (a b e : R × R) : c4mul K (c4mul K a b) e = c4mul K a (c4mul K b e) := by
  apply Prod.ext
  · show (K.add ((K.mul ((K.add ((K.mul (a.1) (b.1))) ((K.neg ((K.mul (a.2) (b.2))))))) (e.1))) ((K.neg ((K.mul ((K.add ((K.mul (a.1) (b.2))) ((K.mul (a.2) (b.1))))) (e.2)))))) = (K.add ((K.mul (a.1) ((K.add ((K.mul (b.1) (e.1))) ((K.neg ((K.mul (b.2) (e.2))))))))) ((K.neg ((K.mul (a.2) ((K.add ((K.mul (b.1) (e.2))) ((K.mul (b.2) (e.1))))))))))
    lib_ring
  · show (K.add ((K.mul ((K.add ((K.mul (a.1) (b.1))) ((K.neg ((K.mul (a.2) (b.2))))))) (e.2))) ((K.mul ((K.add ((K.mul (a.1) (b.2))) ((K.mul (a.2) (b.1))))) (e.1)))) = (K.add ((K.mul (a.1) ((K.add ((K.mul (b.1) (e.2))) ((K.mul (b.2) (e.1))))))) ((K.mul (a.2) ((K.add ((K.mul (b.1) (e.1))) ((K.neg ((K.mul (b.2) (e.2))))))))))
    lib_ring

theorem c4_comm (a b : R × R) : c4mul K a b = c4mul K b a := by
  apply Prod.ext
  · show (K.add ((K.mul (a.1) (b.1))) ((K.neg ((K.mul (a.2) (b.2)))))) = (K.add ((K.mul (b.1) (a.1))) ((K.neg ((K.mul (b.2) (a.2))))))
    lib_ring
  · show (K.add ((K.mul (a.1) (b.2))) ((K.mul (a.2) (b.1)))) = (K.add ((K.mul (b.1) (a.2))) ((K.mul (b.2) (a.1))))
    lib_ring

theorem c4_one (a : R × R) : c4mul K (K.one, K.zero) a = a := by
  apply Prod.ext
  · show (K.add ((K.mul (K.one) (a.1))) ((K.neg ((K.mul (K.zero) (a.2)))))) = a.1
    lib_ring
  · show (K.add ((K.mul (K.one) (a.2))) ((K.mul (K.zero) (a.1)))) = a.2
    lib_ring

theorem c4_distrib (a b e : R × R) :
    c4mul K a (K.add b.1 e.1, K.add b.2 e.2) = (K.add (c4mul K a b).1 (c4mul K a e).1, K.add (c4mul K a b).2 (c4mul K a e).2) := by
  apply Prod.ext
  · show (K.add ((K.mul (a.1) ((K.add (b.1) (e.1))))) ((K.neg ((K.mul (a.2) ((K.add (b.2) (e.2)))))))) = (K.add ((K.add ((K.mul (a.1) (b.1))) ((K.neg ((K.mul (a.2) (b.2))))))) ((K.add ((K.mul (a.1) (e.1))) ((K.neg ((K.mul (a.2) (e.2))))))))
    lib_ring
  · show (K.add ((K.mul (a.1) ((K.add (b.2) (e.2))))) ((K.mul (a.2) ((K.add (b.1) (e.1)))))) = (K.add ((K.add ((K.mul (a.1) (b.2))) ((K.mul (a.2) (b.1))))) ((K.add ((K.mul (a.1) (e.2))) ((K.mul (a.2) (e.1))))))
    lib_ring

/-- **K[i] as a commutative ring.** -/
def cyc4 : DetChain.CRing (R × R) where
  add := fun x y => (K.add x.1 y.1, K.add x.2 y.2)
  mul := c4mul K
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
  mul_assoc := c4_assoc K
  mul_comm := c4_comm K
  one_mul := c4_one K
  distrib := c4_distrib K

end Cyclo4

#print axioms Cyclo4.c4_assoc
#print axioms Cyclo4.c4_comm
#print axioms Cyclo4.c4_one
#print axioms Cyclo4.c4_distrib
#print axioms Cyclo4.cyc4
