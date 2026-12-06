/-
  lang/LucU — T43, cycle 491: the Lucas sequence U_k(s), s = t + 2, as natural numbers (toward p ≡ −1 (mod N) for every N).

  u₀ = 0, d₀ = 1, u_{k+1} = u_k + d_k, d_{k+1} = t·u_{k+1} + d_k   (d_k = u_{k+1} − u_k ≥ 0), so that u_{k+2} + u_k = s·u_{k+1}.
  If z·w = 1 and z + w = s in a commutative ring, then (z − w)·u_k = z^k − w^k: u_k plays the role of gN for the norm-one torus.
    lu, lu_rec      the pair (u_k, d_k);  u_{k+2} + u_k = (t + 2)·u_{k+1}
    lu_emb          (z − w)·emb u_k = z^k − w^k
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import W1.lang.ChebNat

namespace Cheb

open FTAChain

def lu (t : Nat) : Nat → Nat × Nat
  | 0 => (0, 1)
  | k + 1 => ((lu t k).1 + (lu t k).2, t * ((lu t k).1 + (lu t k).2) + (lu t k).2)

theorem lu_rec (t k : Nat) : (lu t (k + 2)).1 + (lu t k).1 = (t + 2) * (lu t (k + 1)).1 := by
  show ((lu t k).1 + (lu t k).2) + (t * ((lu t k).1 + (lu t k).2) + (lu t k).2) + (lu t k).1 = (t + 2) * ((lu t k).1 + (lu t k).2)
  generalize (lu t k).1 = u; generalize (lu t k).2 = d; lib_nat

variable {R : Type} (K : DetChain.CRing R)

theorem lu_emb (t : Nat) (z w : R) (hzw : K.mul z w = K.one)
    (hs : K.add z w = K.add (emb K t) (K.add K.one K.one)) : ∀ k,
    K.mul (K.add z (K.neg w)) (emb K (lu t k).1) = K.add (Frobenius.pw K z k) (K.neg (Frobenius.pw K w k)) ∧
    K.mul (K.add z (K.neg w)) (emb K (lu t k).2) =
      K.add (K.add (Frobenius.pw K z (k + 1)) (K.neg (Frobenius.pw K w (k + 1))))
        (K.neg (K.add (Frobenius.pw K z k) (K.neg (Frobenius.pw K w k))))
  | 0 => by
    refine ⟨?_, ?_⟩
    · show K.mul (K.add z (K.neg w)) K.zero = K.add K.one (K.neg K.one); lib_ring
    · show K.mul (K.add z (K.neg w)) (K.add K.zero K.one) =
        K.add (K.add (K.mul K.one z) (K.neg (K.mul K.one w))) (K.neg (K.add K.one (K.neg K.one))); lib_ring
  | k + 1 => by
    obtain ⟨h0, h1⟩ := lu_emb t z w hzw hs k
    have hu : K.mul (K.add z (K.neg w)) (emb K (lu t (k + 1)).1) =
        K.add (Frobenius.pw K z (k + 1)) (K.neg (Frobenius.pw K w (k + 1))) := by
      show K.mul _ (emb K ((lu t k).1 + (lu t k).2)) = _
      rw [emb_add]
      calc _ = K.add (K.mul (K.add z (K.neg w)) (emb K (lu t k).1)) (K.mul (K.add z (K.neg w)) (emb K (lu t k).2)) := by lib_ring
        _ = _ := by rw [h0, h1]; lib_ring
    refine ⟨hu, ?_⟩
    have ht : emb K t = K.add (K.add z w) (K.neg (K.add K.one K.one)) := by
      calc emb K t = K.add (K.add (emb K t) (K.add K.one K.one)) (K.neg (K.add K.one K.one)) := by lib_ring
        _ = _ := by rw [← hs]
    show K.mul _ (emb K (t * (lu t (k + 1)).1 + (lu t k).2)) = _
    rw [emb_add, emb_mul, ht]
    calc _ = K.add (K.mul (K.add (K.add z w) (K.neg (K.add K.one K.one)))
              (K.mul (K.add z (K.neg w)) (emb K (lu t (k + 1)).1)))
            (K.mul (K.add z (K.neg w)) (emb K (lu t k).2)) := by lib_ring
      _ = _ := by
        rw [hu, h1]
        show _ = K.add (K.add (K.mul (K.mul (Frobenius.pw K z k) z) z) (K.neg (K.mul (K.mul (Frobenius.pw K w k) w) w)))
          (K.neg (K.add (K.mul (Frobenius.pw K z k) z) (K.neg (K.mul (Frobenius.pw K w k) w))))
        show K.add (K.mul _ (K.add (K.mul (Frobenius.pw K z k) z) (K.neg (K.mul (Frobenius.pw K w k) w))))
          (K.add (K.add (K.mul (Frobenius.pw K z k) z) (K.neg (K.mul (Frobenius.pw K w k) w)))
            (K.neg (K.add (Frobenius.pw K z k) (K.neg (Frobenius.pw K w k))))) = _
        generalize Frobenius.pw K z k = a
        generalize Frobenius.pw K w k = c
        calc _ = K.add (K.add (K.add (K.mul (K.mul a z) z) (K.neg (K.mul (K.mul c w) w)))
                (K.neg (K.add (K.mul a z) (K.neg (K.mul c w)))))
              (K.mul (K.add a (K.neg c)) (K.add (K.mul z w) (K.neg K.one))) := by lib_ring
          _ = _ := by rw [hzw]; lib_ring

end Cheb

#print axioms Cheb.lu_rec
#print axioms Cheb.lu_emb
