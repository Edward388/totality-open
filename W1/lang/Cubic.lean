/-
  lang/Cubic — T43, cycle 143: the ring K[t]/(t³ − c) over any commutative ring K.

  Elements a + b t + d t² as triples (a, (b, d)); t³ = c:
    cmul     (a + bt + dt²)(a' + b't + d't²) = (aa' + c(bd' + db')) + (ab' + ba' + c dd') t + (ad' + bb' + da') t²
    cubic    the commutative ring structure (every law by lib_ring, componentwise)
  For K = 𝔽_p, p ≡ 1 (mod 3), and c a non-cube this is 𝔽_{p³} (next cycles: Frobenius t^p = ωt, the norm, MkFF).

  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import W1.lib.RingTac
import W1.lang.Quad

namespace Cubic

variable {R : Type} (K : DetChain.CRing R) (c : R)

def cmul (x y : R × R × R) : R × R × R :=
  (K.add (K.mul (x.1) (y.1)) (K.mul c (K.add (K.mul (x.2.1) (y.2.2)) (K.mul (x.2.2) (y.2.1)))),
   K.add (K.add (K.mul (x.1) (y.2.1)) (K.mul (x.2.1) (y.1))) (K.mul c (K.mul (x.2.2) (y.2.2))),
   K.add (K.add (K.mul (x.1) (y.2.2)) (K.mul (x.2.1) (y.2.1))) (K.mul (x.2.2) (y.1)))

theorem cmul_assoc (a b e : R × R × R) : cmul K c (cmul K c a b) e = cmul K c a (cmul K c b e) := by
  apply Prod.ext
  · show K.add (K.mul (K.add (K.mul (a.1) (b.1)) (K.mul c (K.add (K.mul (a.2.1) (b.2.2)) (K.mul (a.2.2) (b.2.1))))) (e.1)) (K.mul c (K.add (K.mul (K.add (K.add (K.mul (a.1) (b.2.1)) (K.mul (a.2.1) (b.1))) (K.mul c (K.mul (a.2.2) (b.2.2)))) (e.2.2)) (K.mul (K.add (K.add (K.mul (a.1) (b.2.2)) (K.mul (a.2.1) (b.2.1))) (K.mul (a.2.2) (b.1))) (e.2.1)))) = K.add (K.mul (a.1) (K.add (K.mul (b.1) (e.1)) (K.mul c (K.add (K.mul (b.2.1) (e.2.2)) (K.mul (b.2.2) (e.2.1)))))) (K.mul c (K.add (K.mul (a.2.1) (K.add (K.add (K.mul (b.1) (e.2.2)) (K.mul (b.2.1) (e.2.1))) (K.mul (b.2.2) (e.1)))) (K.mul (a.2.2) (K.add (K.add (K.mul (b.1) (e.2.1)) (K.mul (b.2.1) (e.1))) (K.mul c (K.mul (b.2.2) (e.2.2)))))))
    lib_ring
  · apply Prod.ext
    · show K.add (K.add (K.mul (K.add (K.mul (a.1) (b.1)) (K.mul c (K.add (K.mul (a.2.1) (b.2.2)) (K.mul (a.2.2) (b.2.1))))) (e.2.1)) (K.mul (K.add (K.add (K.mul (a.1) (b.2.1)) (K.mul (a.2.1) (b.1))) (K.mul c (K.mul (a.2.2) (b.2.2)))) (e.1))) (K.mul c (K.mul (K.add (K.add (K.mul (a.1) (b.2.2)) (K.mul (a.2.1) (b.2.1))) (K.mul (a.2.2) (b.1))) (e.2.2))) = K.add (K.add (K.mul (a.1) (K.add (K.add (K.mul (b.1) (e.2.1)) (K.mul (b.2.1) (e.1))) (K.mul c (K.mul (b.2.2) (e.2.2))))) (K.mul (a.2.1) (K.add (K.mul (b.1) (e.1)) (K.mul c (K.add (K.mul (b.2.1) (e.2.2)) (K.mul (b.2.2) (e.2.1))))))) (K.mul c (K.mul (a.2.2) (K.add (K.add (K.mul (b.1) (e.2.2)) (K.mul (b.2.1) (e.2.1))) (K.mul (b.2.2) (e.1)))))
      lib_ring
    · show K.add (K.add (K.mul (K.add (K.mul (a.1) (b.1)) (K.mul c (K.add (K.mul (a.2.1) (b.2.2)) (K.mul (a.2.2) (b.2.1))))) (e.2.2)) (K.mul (K.add (K.add (K.mul (a.1) (b.2.1)) (K.mul (a.2.1) (b.1))) (K.mul c (K.mul (a.2.2) (b.2.2)))) (e.2.1))) (K.mul (K.add (K.add (K.mul (a.1) (b.2.2)) (K.mul (a.2.1) (b.2.1))) (K.mul (a.2.2) (b.1))) (e.1)) = K.add (K.add (K.mul (a.1) (K.add (K.add (K.mul (b.1) (e.2.2)) (K.mul (b.2.1) (e.2.1))) (K.mul (b.2.2) (e.1)))) (K.mul (a.2.1) (K.add (K.add (K.mul (b.1) (e.2.1)) (K.mul (b.2.1) (e.1))) (K.mul c (K.mul (b.2.2) (e.2.2)))))) (K.mul (a.2.2) (K.add (K.mul (b.1) (e.1)) (K.mul c (K.add (K.mul (b.2.1) (e.2.2)) (K.mul (b.2.2) (e.2.1))))))
      lib_ring

theorem cmul_comm (a b : R × R × R) : cmul K c a b = cmul K c b a := by
  apply Prod.ext
  · show K.add (K.mul (a.1) (b.1)) (K.mul c (K.add (K.mul (a.2.1) (b.2.2)) (K.mul (a.2.2) (b.2.1)))) = K.add (K.mul (b.1) (a.1)) (K.mul c (K.add (K.mul (b.2.1) (a.2.2)) (K.mul (b.2.2) (a.2.1))))
    lib_ring
  · apply Prod.ext
    · show K.add (K.add (K.mul (a.1) (b.2.1)) (K.mul (a.2.1) (b.1))) (K.mul c (K.mul (a.2.2) (b.2.2))) = K.add (K.add (K.mul (b.1) (a.2.1)) (K.mul (b.2.1) (a.1))) (K.mul c (K.mul (b.2.2) (a.2.2)))
      lib_ring
    · show K.add (K.add (K.mul (a.1) (b.2.2)) (K.mul (a.2.1) (b.2.1))) (K.mul (a.2.2) (b.1)) = K.add (K.add (K.mul (b.1) (a.2.2)) (K.mul (b.2.1) (a.2.1))) (K.mul (b.2.2) (a.1))
      lib_ring

theorem cone_mul (a : R × R × R) : cmul K c (K.one, K.zero, K.zero) a = a := by
  apply Prod.ext
  · show K.add (K.mul (K.one) (a.1)) (K.mul c (K.add (K.mul (K.zero) (a.2.2)) (K.mul (K.zero) (a.2.1)))) = a.1
    lib_ring
  · apply Prod.ext
    · show K.add (K.add (K.mul (K.one) (a.2.1)) (K.mul (K.zero) (a.1))) (K.mul c (K.mul (K.zero) (a.2.2))) = a.2.1
      lib_ring
    · show K.add (K.add (K.mul (K.one) (a.2.2)) (K.mul (K.zero) (a.2.1))) (K.mul (K.zero) (a.1)) = a.2.2
      lib_ring

theorem cdistrib (a b e : R × R × R) :
    cmul K c a (K.add b.1 e.1, K.add b.2.1 e.2.1, K.add b.2.2 e.2.2)
      = (K.add (cmul K c a b).1 (cmul K c a e).1, K.add (cmul K c a b).2.1 (cmul K c a e).2.1, K.add (cmul K c a b).2.2 (cmul K c a e).2.2) := by
  apply Prod.ext
  · show K.add (K.mul (a.1) (K.add b.1 e.1)) (K.mul c (K.add (K.mul (a.2.1) (K.add b.2.2 e.2.2)) (K.mul (a.2.2) (K.add b.2.1 e.2.1)))) = K.add (K.add (K.mul (a.1) (b.1)) (K.mul c (K.add (K.mul (a.2.1) (b.2.2)) (K.mul (a.2.2) (b.2.1))))) (K.add (K.mul (a.1) (e.1)) (K.mul c (K.add (K.mul (a.2.1) (e.2.2)) (K.mul (a.2.2) (e.2.1)))))
    lib_ring
  · apply Prod.ext
    · show K.add (K.add (K.mul (a.1) (K.add b.2.1 e.2.1)) (K.mul (a.2.1) (K.add b.1 e.1))) (K.mul c (K.mul (a.2.2) (K.add b.2.2 e.2.2))) = K.add (K.add (K.add (K.mul (a.1) (b.2.1)) (K.mul (a.2.1) (b.1))) (K.mul c (K.mul (a.2.2) (b.2.2)))) (K.add (K.add (K.mul (a.1) (e.2.1)) (K.mul (a.2.1) (e.1))) (K.mul c (K.mul (a.2.2) (e.2.2))))
      lib_ring
    · show K.add (K.add (K.mul (a.1) (K.add b.2.2 e.2.2)) (K.mul (a.2.1) (K.add b.2.1 e.2.1))) (K.mul (a.2.2) (K.add b.1 e.1)) = K.add (K.add (K.add (K.mul (a.1) (b.2.2)) (K.mul (a.2.1) (b.2.1))) (K.mul (a.2.2) (b.1))) (K.add (K.add (K.mul (a.1) (e.2.2)) (K.mul (a.2.1) (e.2.1))) (K.mul (a.2.2) (e.1)))
      lib_ring

def cubic : DetChain.CRing (R × R × R) where
  add := fun x y => (K.add x.1 y.1, K.add x.2.1 y.2.1, K.add x.2.2 y.2.2)
  mul := cmul K c
  neg := fun x => (K.neg x.1, K.neg x.2.1, K.neg x.2.2)
  zero := (K.zero, K.zero, K.zero)
  one := (K.one, K.zero, K.zero)
  add_assoc := fun _ _ _ => Prod.ext (K.add_assoc _ _ _) (Prod.ext (K.add_assoc _ _ _) (K.add_assoc _ _ _))
  add_comm := fun _ _ => Prod.ext (K.add_comm _ _) (Prod.ext (K.add_comm _ _) (K.add_comm _ _))
  zero_add := fun _ => Prod.ext (K.zero_add _) (Prod.ext (K.zero_add _) (K.zero_add _))
  add_neg := fun _ => Prod.ext (K.add_neg _) (Prod.ext (K.add_neg _) (K.add_neg _))
  mul_assoc := cmul_assoc K c
  mul_comm := cmul_comm K c
  one_mul := cone_mul K c
  distrib := cdistrib K c

end Cubic

#print axioms Cubic.cmul_assoc
#print axioms Cubic.cmul_comm
#print axioms Cubic.cone_mul
#print axioms Cubic.cdistrib
#print axioms Cubic.cubic
